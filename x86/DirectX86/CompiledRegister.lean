module

public import DirectX86.RegisterFile
public import DirectX86.RuntimeRun
public import DirectX86.ImageProof

/-! A selected register function executes the same all-input computation
as the decoded Wasm, starting at the entry of the actual linked function. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Runtime
variable {arity : Nat}

theorem selected_run {m : Wasm.Module} {idx : Nat} {t : Tree arity}
    (sel : Native.selected m idx arity = some t) :
    arity ≤ 3 ∧ ∃ extra : Nat, ∀ args : Fin arity → UInt64,
      ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : Wasm.HostEnv α),
        Wasm.run (fuel + extra + 1) m idx st (params args).reverse host =
          .Success [.i64 (t.close args).eval.toUInt64] st := by
  unfold Native.selected at sel
  split at sel
  · exact lowerFunction_run sel
  · contradiction

theorem selected_signature {m : Wasm.Module} {i : Nat} {fn : Wasm.Function} {t : Tree arity}
    (atFn : m.funcs[i]? = some fn)
    (sel : Native.selected m (m.imports.length + i) arity = some t) :
    fn.params = List.replicate arity .i64 ∧ fn.results = [.i64] := by
  unfold Native.selected at sel
  split at sel <;> try contradiction
  unfold lowerFunction at sel
  split at sel <;> try contradiction
  by_cases imports : m.imports = []
  · by_cases sig : fn.params = List.replicate arity .i64 ∧ fn.results = [.i64]
    · exact sig
    simp [lowerCalls, lowerBranch, Structured.lower, imports, atFn, sig] at sel
  · cases found : m.funcs[m.imports.length+i]? <;>
      simp [lowerCalls, lowerBranch, Structured.lower, found, imports] at sel

#print axioms selected_signature
#print axioms selected_run

end LeanExe.X86.Register

namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Runtime LeanExe.X86.Register
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def RunsRegister (exe : Disk) (pos size charge : Nat) {k : Nat} (t : Tree k)
    (mod : Wasm.Module) (idx : Nat) : Prop :=
  ∃ extra : Nat, ∀ words : Words,
    let tuple := args k words
    let y := (t.close tuple).eval.toUInt64
    (∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : Wasm.HostEnv α),
      Wasm.run (fuel + extra + 1) mod idx st (params tuple).reverse host = .Success [.i64 y] st) ∧
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start m : Nat}
      {sp base p q balance low : U64} {caller scratch tmp : Words},
      let len := exitAt k (body t) + 21
      MappedCall exe pos len size (size/8) X a v start m sp base p q balance caller words scratch →
      Temporaries exe pos len (peak t) X v start m sp base p q low tmp →
      Budget.restartSafe X.config → charge ≤ balance.toNat → k ≤ m → 0 < m →
      Reaches X (Copy.Success X a v (caller 2).toBitVec p q balance low sp m words y)
        (registerSteps t words) a v

theorem image_register {text : ByteArray} {m : Wasm.Module} {exe : Disk} {code : Nat}
    {entries : Array Nat} {fn : Wasm.Function} {i : Nat} {t : Tree fn.numParams}
    (image : compile m = .ok ⟨text, entries⟩)
    (same : text.data.toList = exe.bytes code text.size)
    (atFn : m.funcs[i]? = some fn)
    (sel : selected m (m.imports.length+i) fn.numParams = some t) :
    let idx := m.imports.length+i
    let len := exitAt fn.numParams (body t)+21
    ∃ off, entries[idx]? = some off ∧
      off + len = entries[idx+1]?.getD text.size ∧ off + len ≤ text.size ∧
      let size := readWord text (off+34)
      let charge := readWord text (off+1)
      size % 16 = 8 ∧ fn.numParams < size / 8 ∧ charge = size + 24 + 8 * peak t ∧
      charge < 2^31 ∧ RejectsLinked exe (code+off) len size charge ∧
      RunsRegister exe (code+off) size charge t m idx := by
  obtain ⟨off, entry, span, fit, frame, window, reject⟩ :=
    image_register_code image same atFn sel
  obtain ⟨small, extra, run⟩ := selected_run sel
  have room : fn.numParams < readWord text (off+34) / 8 := by
    have cap := frame.capacity
    rw [(selected_signature atFn sel).2, List.length_singleton] at cap
    unfold Wasm.Function.numParams
    omega
  refine ⟨off, entry, span, fit, frame.alignment, room,
    frame.accounts, frame.bounded, reject, extra, ?_⟩
  intro words
  refine ⟨fun fuel st env => run _ fuel st env, ?_⟩
  intro X a v start m sp base p q balance low caller scratch tmp len layout temp policy funds count space
  exact register_call frame window (copies_for_register small) small room
    layout temp policy funds count space

#print axioms image_register

theorem Artifacts.compiled_register {src : ByteArray} {m : Wasm.Module} {obj exe : Disk}
    {entries : Array Nat} {fn : Wasm.Function} {i : Nat} {t : Tree fn.numParams}
    (files : Artifacts src m obj exe) (table : obj.entries = some entries)
    (image : compile m = .ok ⟨obj.text, entries⟩)
    (atFn : m.funcs[i]? = some fn)
    (sel : selected m (m.imports.length+i) fn.numParams = some t) :
    let idx := m.imports.length+i
    let len := exitAt fn.numParams (body t)+21
    Object.compileObject src = .ok obj.contents ∧
    ∃ code off, locate obj exe .code = some code ∧ entries[idx]? = some off ∧
      off + len = entries[idx+1]?.getD (obj.length 1) ∧ off + len ≤ obj.length 1 ∧
      let size := readWord obj.text (off+34)
      let charge := readWord obj.text (off+1)
      size % 16 = 8 ∧ fn.numParams < size / 8 ∧ charge = size + 24 + 8 * peak t ∧
      charge < 2^31 ∧ RejectsLinked exe (code+off) len size charge ∧
      RunsRegister exe (code+off) size charge t m idx := by
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have length : obj.text.size = obj.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← length] at same
  obtain ⟨off, result⟩ := image_register image same atFn sel
  refine ⟨files.exact table image, code, off, loc, ?_⟩
  simpa only [length] using result

#print axioms Artifacts.compiled_register

end LeanExe.X86.Link
