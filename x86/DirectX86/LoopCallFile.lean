import DirectX86.ControlCompiler
import DirectX86.LoopCallObject

/-! The generic compiler rule handles the unmodified two-function file.
This proof does not import the example-specific native body proof. -/

set_option Elab.async false

open X86 X86.Demo
open X86.User hiding Image
namespace LeanExe.X86.LoopCall
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.Dispatch Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

private def compiled : Image := ⟨obj.text, #[0,185]⟩

-- Check the section witness independently against the object. Literal
-- bytes avoid reconstructing the entire section during each read.
private def text := binary_file% "../../build/x86/loop-call/text.bin"
private def candidate : Image := ⟨text, #[0,185]⟩

private theorem same : compiled = candidate := by
  have eq : obj.text = text := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change ((obj.bytes 64 (obj.length 1)).toByteArray).data.toList = _
    rw [List.toList_data_toByteArray]
    decide +kernel
  unfold compiled candidate
  rw [eq]

private theorem child : candidate.verifyCall source 0 Madd.fn = true := by decide +kernel

private def payload := (text.data.toList.drop 268).take 276

private theorem recovered :
    Dynamic.recover candidate.code candidate.entries (source.imports.length+1) fn.numParams =
      (7, payload) := by
  simp only [Dynamic.recover, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop]
  decide +kernel

private theorem frame :
    checkFlow candidate.code candidate.entries (source.imports.length+1)
      fn.numParams 7 payload = true := by
  simp only [checkFlow, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  decide +kernel

private theorem combined : Control.usesRoute source fn = true := by decide +kernel

private theorem available : Control.dependencies source
    (Control.rounds source candidate source.funcs.length) (Control.sites fn) = true := by
  have first : (Control.rounds source candidate source.funcs.length)[0]? = some true := by
    change (Control.rounds source candidate (1+1))[0]? = some true
    have lookup : source.funcs[0]? = some Madd.fn := rfl
    rw [Control.rounds, List.getElem?_map, List.getElem?_zipIdx, lookup]
    simp only [Option.map_some, Nat.zero_add, child, Bool.true_or]
  change ((Control.rounds source candidate source.funcs.length)[0]?.getD false && true) = true
  rw [first]
  rfl

private theorem caller : candidate.fallback source 1 fn = true := by
  have directGraph : Control.recursive source fn = false := by decide +kernel
  rw [Image.fallback, directGraph, ite_eq_right Bool.false_ne_true,
    ite_eq_left combined, Control.routed, ite_eq_left available]
  simp only [Control.inspectRoute, recovered, frame]
  decide +kernel

theorem certified : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  change compiled.checkExecution source = true
  rw [same, Image.checkExecution]
  change (true && [(Madd.fn, 0), (fn, 1)].all
    (fun (fn, i) => candidate.verifyCall source i fn || candidate.fallback source i fn)) = true
  simp only [List.all_cons, child, caller, Bool.true_or, Bool.or_true, List.all_nil, Bool.and_self]

theorem installed :
    ∃ pos, locate obj exe .code = some pos ∧ MovingCalls source compiled exe pos 1 fn := by
  obtain ⟨_, entries, pos, tab, loc, calls⟩ :=
    files.checked_executions (by decide +kernel) certified
  have table : obj.entries = some #[0,185] := by decide +kernel
  rw [table] at tab
  cases tab
  have call : compiled.contract source exe pos 1 fn := calls 1 fn rfl
  have path : compiled.verifyCall source 1 fn = false := by
    rw [same]
    decide +kernel
  have directGraph : Control.recursive source fn = false := by decide +kernel
  rw [Image.contract, directGraph, Bool.false_and, ite_eq_right Bool.false_ne_true,
    combined, path, ite_eq_left (by rfl)] at call
  exact ⟨pos, loc, call⟩

def answer (ws : Words) : UInt64 := ws 2 + ws 0 * ws 1

theorem result (ws : Words) : WordResult source 1 3 ws (answer ws) :=
  ⟨(ws 0).toNat+3, fun fuel st host =>
    LoopCall.run st host (fuel+(ws 0).toNat) (ws 0) (ws 1) (ws 2) (by omega)⟩

theorem correct :
    Encoding.decode wasm = .ok source ∧ source.findExport "loopCall" = some 1 ∧
    Object.compileObject wasm = .ok obj.contents ∧
    Object.compileChecked wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    ∃ code, locate obj exe .code = some code ∧
      let size := readWord obj.text (185+34)
      let charge := readWord obj.text (185+1)
      RejectsLinked exe (code+185) (obj.text.size-185) size charge ∧
      ∀ args, WordResult source 1 3 args (answer args) ∧
        Continues source 1 3 args (answer args) ∧
        ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
          {sp base low p q balance : U64} {caller scratch : Words},
          MappedCall exe (code+185) (obj.text.size-185) size (size/8) X a v (start+185) count sp base p q
            balance caller args scratch →
          Control.Available source compiled exe code X v start base low p
            (balance - Bits.ofNat 64 charge) (Control.sites fn) →
          start+obj.text.size ≤ low.toNat → low.toNat ≤ base.toNat →
          (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
          Budget.restartSafe X.config → charge ≤ balance.toNat → 3 ≤ count →
          ∀ {Q : IntRegs → MachineView → Prop},
            (∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance low sp count
              args (answer args) b w → Path X Q b w) →
            Path X Q a v := by
  obtain ⟨code, loc, off, entry, reject, execute⟩ := installed
  change some 185 = some off at entry
  cases entry
  refine ⟨decoded, rfl, exact_object, certified, files, code, loc, reject, ?_⟩
  intro args
  have src := result args
  refine ⟨src, src.continues (fn := fn) rfl rfl rfl, ?_⟩
  intro X a v start count sp base low p q balance caller scratch init av below depth vec
    policy paid room Q next
  obtain ⟨fuel, enough⟩ := src
  exact (execute (args := args) trivial (enough 0 (source.initialStore : Store Unit) {})
    init av below depth vec policy paid room (by omega)).bind next

#print axioms certified
#print axioms installed
#print axioms result
#print axioms correct

end LeanExe.X86.LoopCall
