module

public import LeanExe.Optimization.Advanced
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

theorem within (heap : Heap) (store : Store Unit) (bytes : Nat) :
    heap.Within store m bytes = heap.Within store n bytes := by
  rw [← eq.metadata]
  rfl

theorem heapEntry {α β : Type} [Represent α] [Represent β] {entry : Nat}
    {f : α → β} {aborts : Bool} {pre : α → Heap → Store Unit → Prop}
    {post : α → Heap → Store Unit → Heap → Store Unit → Prop}
    (source : ImplementsA aborts m entry f pre post) :
    ImplementsA aborts n entry f pre post := by
  intro env store heap params x atHeap before args separate cap
  apply eq.transfer
  apply source env store heap params x atHeap before args separate
  rw [← eq.metadata]
  exact cap

theorem callSpec {α β : Type} [Represent α] [Represent β] {entry : Nat}
    {tables : List (Array UInt64)} {f : α → β} {bound : α → Nat}
    (source : CallSpec m tables entry f bound) : CallSpec n tables entry f bound := by
  have ready (heap : Heap) (store : Store Unit) :
      Ready m tables heap store = Ready n tables heap store := by
    rw [← eq.metadata]
    rfl
  intro env heap store args x hr hb moves space
  rw [← ready] at hr
  have available := (eq.within heap store (bound x)).mpr space
  have h := eq.transfer (source env heap store args x hr hb moves available)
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

theorem localsOfEquivalent {source target : Module} (eq : Equivalent source target)
    (limit : ∀ f ∈ source.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals) :
    ∀ f ∈ target.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals := by
  intro f hf
  have mem := List.mem_map_of_mem (f := fun g : Wasm.Function => { g with body := [] }) hf
  rw [eq.frames] at mem
  obtain ⟨old, ho, same⟩ := List.mem_map.mp mem
  have layout := congrArg Wasm.Function.locals same
  change old.locals = f.locals at layout
  rw [← layout]
  exact limit old ho

theorem fileOfEquivalent {source target : Module} {output : ByteArray}
    (eq : Equivalent source target)
    (limit : ∀ f ∈ source.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode target = .ok output) : OptimizedFile source output := by
  exact ⟨target, Encoding.decode_encode _ _ (localsOfEquivalent eq limit) bytes, eq⟩

theorem rewrittenFile (edit : Rewrite) {source : Module} {output : ByteArray}
    (forms : ∀ f ∈ source.funcs, Encoding.checkProgramForm f.body = true)
    (limit : ∀ f ∈ source.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (rewriteBodies edit source) = .ok output) :
    OptimizedFile source output :=
  fileOfEquivalent (Rewrite.correct edit source
    (fun f hf => Encoding.checkProgramForm_sound (forms f hf))) limit bytes

theorem optimizedFile {source : Module} {output : ByteArray}
    (forms : ∀ f ∈ source.funcs, Encoding.checkProgramForm f.body = true)
    (limit : ∀ f ∈ source.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (rewriteBodies simplify source) = .ok output) :
    OptimizedFile source output := rewrittenFile simplify forms limit bytes

open Wasm.Encoding in
private theorem codeForms {data : Spec.Bytes} {fs : List Wasm.Function}
    (items : Spec.Items (Spec.Sized Spec.CodeBody) data fs) :
    ∀ f ∈ fs, checkProgramForm f.body = true := by
  induction items with
  | nil => simp
  | cons _ _ f fs sized _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | member
    · cases sized with
      | intro _ _ _ _ payload =>
        cases payload with
        | intro _ _ _ _ instructions =>
          exact checkProgramForm_complete (ProgramForm.of_spec instructions)
    · exact ih g member

/-- A successful encoding already certifies the form of every output
body. Recover that evidence instead of computing the rewrite a second time. -/
theorem formsOfEncoding {m : Module} {bytes : ByteArray}
    (ok : Encoding.encode m = .ok bytes) :
    ∀ f ∈ m.funcs, Encoding.checkProgramForm f.body = true := by
  have h := Encoding.encode_correct m bytes ok
  unfold Encoding.Encodes at h
  generalize bytes.data.toList = bs at h
  cases h with
  | intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ codes _ =>
    cases codes with
    | intro _ _ _ _ vec =>
      cases vec with
      | intro _ _ _ _ items => exact codeForms items

theorem rangeFile {source : Module} {output : ByteArray}
    (forms : ∀ f ∈ source.funcs, Encoding.checkProgramForm f.body = true)
    (limit : ∀ f ∈ source.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (transformed rangeEdit source) = .ok output) :
    OptimizedFile source output :=
  fileOfEquivalent (transformed_correct rangeEdit source forms (formsOfEncoding bytes)) limit bytes

theorem aliasFile {source : Module} {output : ByteArray}
    (forms : ∀ f ∈ source.funcs, Encoding.checkProgramForm f.body = true)
    (limit : ∀ f ∈ source.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (transformed aliasEdit source) = .ok output) :
    OptimizedFile source output :=
  fileOfEquivalent (transformed_correct aliasEdit source forms (formsOfEncoding bytes)) limit bytes

theorem advancedFile {source : Module} {output : ByteArray}
    (forms : ∀ f ∈ source.funcs, Encoding.checkProgramForm f.body = true)
    (limit : ∀ f ∈ source.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (optimized source) = .ok output) :
    OptimizedFile source output :=
  fileOfEquivalent (optimized_correct source forms (formsOfEncoding bytes)) limit bytes

end Verified.Memory
