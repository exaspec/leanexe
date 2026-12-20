module

public import DirectX86.ControlProgram
public import DirectX86.ObjectCalls

/-! Native execution of a terminating source invocation, from an installed
function entry through RET. The body check uses the actual image bytes.
The caller supplies neither a machine trace nor a loop invariant. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

def PathCall (m : Module) (text : ByteArray) (entries : Array Nat) (e : Disk)
    (code i : Nat) (fn : Function) : Prop :=
  let idx := m.imports.length+i
  let stop := entries[idx+1]?.getD text.size
  ∃ off, entries[idx]? = some off ∧ off + 59 ≤ stop ∧ stop ≤ text.size ∧
    let size := readWord text (off+34)
    let charge := readWord text (off+1)
    RejectsLinked e (code+off) (stop-off) size charge ∧
    ∀ {α : Type} {st : Store α} {host : HostEnv α} {fuel : Nat} {y : UInt64}
      {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
      {sp base p q balance : U64} {caller args scratch : Words},
      run (fuel+1) m idx st (arguments fn.numParams args).reverse host = .Success [.i64 y] st →
      MappedCall e (code+off) (stop-off) size (size/8) X a v start count sp base p q
        balance caller args scratch →
      Budget.restartSafe X.config → charge ≤ balance.toNat → fn.numParams ≤ count → 0 < count →
      Path X (Copy.Success X a v (caller 2).toBitVec p q balance base sp count args y) a v

theorem image_path {m : Module} {text : ByteArray} {e : Disk} {code : Nat}
    {entries : Array Nat} {i k n : Nat} {fn : Function} {body : List UInt8}
    {r : Control.Region} {suffix : Program}
    (image : compile m = .ok ⟨text, entries⟩) (installed : text.data.toList = e.bytes code text.size)
    (lookup : m.funcs[i]? = some fn)
    (checked : Control.Checked fn k n body r suffix)
    (ok : checkFlow text entries (m.imports.length+i) k n body = true) :
    PathCall m text entries e code i fn := by
  obtain ⟨off, entry, room, fit, frame, reject⟩ := image_frame image installed lookup
  refine ⟨off, entry, room, fit, reject, ?_⟩
  simp only [checkFlow, entry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left] at ok
  obtain ⟨⟨⟨⟨⟨stop, size⟩, space⟩, get⟩, put⟩, same⟩ := ok
  have within : off+38 + (argumentsBytes k ++ (body ++ Copy.normalBytes k)).length ≤ text.size := by
    have extent : exitAt k body = 38 + (15*k + body.length + 39) := rfl
    have normal : (Copy.normalBytes k).length = 19 := rfl
    simp only [List.length_append, Copy.argLength, normal]
    omega
  rw [installed, e.sliceBytes _ _ (off+38) _ within, ← Nat.add_assoc code off 38] at same
  have mapped : e.codeSlice (code+off+38) (Copy.window k body).length = Copy.window k body := by
    unfold Disk.codeSlice Copy.window
    simp only [List.length_append, List.length_map] at same ⊢
    rw [same, List.map_append, List.map_append]
  have arity : fn.numParams = k := by simp [Function.numParams, checked.params]
  rw [← stop, show off + (exitAt k body + 21) - 21 = off + exitAt k body by omega,
    ← Nat.add_assoc] at frame
  rw [← stop, Nat.add_sub_cancel_left, arity, size]
  intro α st host fuel y X a v start count sp base p q balance caller args scratch
    source init policy paid params existsSlot
  refine Copy.invokePath frame policy paid (init.layout mapped) ⟨get, put⟩ params existsSlot space ?_
  apply checked.execute lookup (fuel := fuel) (st := st) (host := host)
  rw [arguments_placed]
  exact source

namespace Dynamic

/-- Recover the slot count and the interval between the two copies. -/
def recover (text : ByteArray) (entries : Array Nat) (idx k : Nat) : Nat × List UInt8 :=
  let off := entries[idx]?.getD 0
  let stop := entries[idx+1]?.getD text.size
  (readWord text (off+34) / 8, (text.extract (off+38+15*k) (stop-60)).data.toList)

def validate (text : ByteArray) (entries : Array Nat) (idx k : Nat) (r : Control.Region)
    (suffix : Program) : Bool :=
  let (n, body) := recover text entries idx k
  checkFlow text entries idx k n body && Control.checkBody k n body r suffix

theorem valid {m : Module} {text : ByteArray} {e : Disk} {code : Nat} {entries : Array Nat}
    {i k : Nat} {r : Control.Region} {suffix : Program} {fn : Function}
    (image : compile m = .ok ⟨text, entries⟩) (installed : text.data.toList = e.bytes code text.size)
    (lookup : m.funcs[i]? = some fn) (params : fn.params = List.replicate k .i64)
    (locals : fn.locals = []) (results : fn.results = [.i64])
    (program : fn.body = r.program ++ suffix)
    (ok : validate text entries (m.imports.length+i) k r suffix = true) :
    PathCall m text entries e code i fn := by
  simp only [validate, Bool.and_eq_true] at ok
  exact image_path image installed lookup ⟨params, locals, results, program, ok.2⟩ ok.1

end Dynamic

theorem Artifacts.path_calls {src : ByteArray} {m : Module} {o e : Disk}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compileObject src = .ok o.contents) :
    ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
      ∀ i fn k (r : Control.Region) suffix, m.funcs[i]? = some fn →
        fn.params = List.replicate k .i64 → fn.locals = [] → fn.results = [.i64] →
        fn.body = r.program ++ suffix →
        Dynamic.validate o.text entries (m.imports.length+i) k r suffix = true →
        PathCall m o.text entries e code i fn := by
  obtain ⟨entries, table, image⟩ := (files.compile_iff fits).mp compiled
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← len] at same
  exact ⟨entries, code, table, loc, fun _ _ _ _ _ => Dynamic.valid image same⟩

#print axioms image_path
#print axioms Dynamic.valid
#print axioms Artifacts.path_calls

end LeanExe.X86.Link
