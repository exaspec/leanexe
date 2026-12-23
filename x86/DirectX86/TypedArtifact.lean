module

public import DirectX86.ControlSimulation

/-! A scalar export in the first and only text interval. Combine an
all-input Wasm equation with checked compilation and file preservation. -/

@[expose] public section

open X86 X86.Demo
open X86.User hiding Image
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch Wasm

def ScalarExport (wasm : ByteArray) (source : Module) (obj exe : Disk)
    (name : String) (fn : Function) (depth : Nat) (answer : Words → Value) : Prop :=
  Encoding.decode wasm = .ok source ∧ source.findExport name = some 0 ∧
  Object.compileObject wasm = .ok obj.contents ∧
  Object.compileChecked wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
  ∃ code, locate obj exe .code = some code ∧
    let size := readWord obj.text 34
    let charge := readWord obj.text 1
    RejectsLinked exe code obj.text.size size charge ∧
    ∀ args, Typed.Source source 0 fn args (answer args) depth ∧
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
        {sp bp p q balance : U64} {caller scratch : Words},
        MappedCall exe code obj.text.size size (size/8) X a v start count sp bp p q
          balance caller args scratch →
        start+obj.text.size ≤ bp.toNat →
        (q.toNat + 8*count ≤ bp.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
        Budget.restartSafe X.config → charge ≤ balance.toNat →
        max fn.numParams 1 ≤ count →
        ∀ {Q : IntRegs → MachineView → Prop},
          (∀ b w, Copy.Success X a v (caller 2).toBitVec p q balance bp sp count
            args (Typed.bits (answer args)) b w → Path X Q b w) →
          Path X Q a v

variable {wasm : ByteArray} {source : Module} {obj exe : Disk} {fn : Function}

theorem Artifacts.scalar (files : Artifacts wasm source obj exe) (fits : obj.size < 2^64)
    (certified : Object.compileChecked wasm = .ok obj.contents)
    (table : obj.entries = some #[0]) (lookup : source.funcs[0]? = some fn)
    (mixed : Typed.useScalar source fn = true) (leaf : (Typed.transfers fn || Typed.calls fn) = false)
    (stack : (Native.Image.mk obj.text #[0]).verifyCall source 0 fn = false) :
    ∃ pos, locate obj exe .code = some pos ∧
      Implements source ⟨obj.text, #[0]⟩ exe pos 0 fn .scalar .typed := by
  obtain ⟨_, entries, pos, tab, loc, calls⟩ := files.checked_implements fits certified
  rw [table] at tab
  cases tab
  have call := calls 0 fn lookup
  have small : Typed.needsDepth source fn = false := by
    have c : Typed.calls fn = false := (Bool.or_eq_false_iff.mp leaf).2
    simp [Typed.needsDepth, c]
  simp only [storage, convention, mixed, stack, leaf, small, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte] at call
  exact ⟨pos, loc, call⟩

theorem Artifacts.scalarExport {name : String} {answer : Words → Value} {depth : Nat}
    (files : Artifacts wasm source obj exe)
    (certified : Object.compileChecked wasm = .ok obj.contents)
    (imports : source.imports = []) (find : source.findExport name = some 0)
    (installed : ∃ pos, locate obj exe .code = some pos ∧
      Implements source ⟨obj.text, #[0]⟩ exe pos 0 fn .scalar .typed)
    (eval : ∀ args, Typed.Source source 0 fn args (answer args) depth) :
    ScalarExport wasm source obj exe name fn depth answer := by
  obtain ⟨code, loc, simulation⟩ := installed
  have installedFrame := simulation
  obtain ⟨off, entry, reject, _⟩ := installedFrame
  rw [imports] at entry reject
  change some 0 = some off at entry
  cases entry
  refine ⟨files.decoded, find, Object.checked_ordinary certified, certified, files,
    code, loc, reject, ?_⟩
  intro args
  refine ⟨eval args, ?_⟩
  intro X a v start count sp bp p q balance caller scratch init below vec policy paid room Q next
  have src := eval args 0 (source.initialStore : Store Unit) {} []
  rw [List.append_nil] at src
  have eq : source.imports.length+0 = 0 := by rw [imports]; rfl
  refine simulation.then_scalar (off := 0) (base := start) (args := args)
    (scratch := scratch) (by rw [eq]; rfl)
    src ?_ ?_ vec policy paid (by omega) (by omega) next
  · rw [eq]
    exact init
  · rw [eq]
    exact below

#print axioms Artifacts.scalar
#print axioms Artifacts.scalarExport

end LeanExe.X86.Link
