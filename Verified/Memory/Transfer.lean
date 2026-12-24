module

public import LeanExe.Optimization.Peephole
public import Verified.Call

@[expose] public section

/-! Use a module equivalence to keep a verified result, its ownership
conditions and its existing allowance for heap growth. -/

namespace LeanExe.Optimization.Equivalent

open Wasm LeanExe.Pipeline Verified

variable {m n : Module} (eq : Equivalent m n)
include eq

theorem transfer {σ : Type} {env : HostEnv σ} {entry : Nat} {st : Store σ}
    {args : List Value} {post : Store σ → List Value → Prop} {aborts : Bool}
    (source : Runs aborts env m entry st args post) : Runs aborts env n entry st args post := by
  obtain ⟨start, returns⟩ := source
  refine ⟨start, fun fuel ge => ?_⟩
  have good := returns fuel ge
  rw [← (eq.runs fuel entry st args env).exact_of_valid]
  · exact good
  · intro msg invalid
    rw [invalid] at good
    cases aborts <;> simp [Trapped] at good

theorem pureEntry {α β : Type} [Scalar α] [Scalar β] {entry : Nat} {f : α → β}
    {aborts : Bool} (source : ImplementsPureA aborts m entry f) :
    ImplementsPureA aborts n entry f :=
  fun env st x => eq.transfer (source env st x)

theorem callSpec {α β : Type} [Represent α] [Represent β] {entry : Nat}
    {tables : List (Array UInt64)} {f : α → β} {bound : α → Nat}
    (source : CallSpec m tables entry f bound) : CallSpec n tables entry f bound := by
  have ready (heap : Heap) (store : Store Unit) :
      Ready m tables heap store = Ready n tables heap store := by
    rw [← eq.metadata]
    rfl
  intro env heap store args x hr hb moves space
  rw [← ready] at hr
  have within : heap.Within store m (bound x) := by
    rw [← eq.metadata]
    exact space
  have h := eq.transfer (source env heap store args x hr hb moves within)
  simp only [ready] at h
  exact h

end LeanExe.Optimization.Equivalent

namespace Verified.Memory

open LeanExe.Optimization Wasm

/-- The output bytes decode to a module equivalent to the specified input.
The kernel only has to compute the instruction form check and the encoding
of the optimized bodies. The decoder is handled by the round trip. -/
def OptimizedFile (source : Module) (output : ByteArray) : Prop :=
  ∃ target, Encoding.decode output = .ok target ∧ Equivalent source target

theorem optimizedFile {source : Module} {output : ByteArray}
    (forms : ∀ f ∈ source.funcs, Encoding.checkProgramForm f.body = true)
    (limit : ∀ f ∈ source.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (rewriteBodies simplify source) = .ok output) :
    OptimizedFile source output := by
  refine ⟨_, Encoding.decode_encode _ _ ?_ bytes, Rewrite.correct simplify source
    (fun f hf => Encoding.checkProgramForm_sound (forms f hf))⟩
  intro f hf
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hf
  exact limit old ho

end Verified.Memory
