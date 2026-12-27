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

theorem call {α β : Type} [Represent α] [Represent β] {entry : Nat}
    {tables : List (Array UInt64)} {f : α → β}
    {pre : α → Heap → Store Unit → Prop} {post : α → Heap → Store Unit → Heap → Store Unit → Prop}
    (source : Verified.Call m tables entry f pre post) : Verified.Call n tables entry f pre post := by
  have ready (heap : Heap) (store : Store Unit) :
      Ready m tables heap store = Ready n tables heap store := by
    rw [← eq.metadata]
    rfl
  intro env heap store args x hr hb moves before
  rw [← ready] at hr
  have h := eq.transfer (source env heap store args x hr hb moves before)
  simp only [ready] at h
  exact h

theorem callSpec {α β : Type} [Represent α] [Represent β] {entry : Nat}
    {tables : List (Array UInt64)} {f : α → β} {bound : α → Nat}
    (source : CallSpec m tables entry f bound) : CallSpec n tables entry f bound := by
  unfold CallSpec at source ⊢
  have h := eq.call source
  simp only [eq.within] at h
  exact h

theorem potentialEntry {α β : Type} {ra : Represent α} {rb : Represent β}
    {pre : α → Prop} {fits : α → Bool}
    {potIn : Store Unit → List Value → α → Nat} {potOut : Store Unit → List Value → β → Nat}
    {aborts : Bool} {entry : Nat} {f : α → β} {bound : α → Nat} {pool : Bytes.LiteralPool}
    (source : @ImplementsP α β ra rb pre fits potIn potOut aborts m entry f bound pool) :
    @ImplementsP α β ra rb pre fits potIn potOut aborts n entry f bound pool := by
  intro env store heap params x before atHeap input borrowed separate cap
  have run := source env store heap params x before atHeap input borrowed separate
    (by rw [← eq.metadata]; exact cap)
  have room (k : Nat) : decide (heap.Within store m k) = decide (heap.Within store n k) := by
    rw [← eq.metadata]
    rfl
  rw [room] at run
  exact eq.transfer run

theorem funSpec {g : Sig} {idx : Nat} {F : Env g.params → g.result.denote}
    {pf : List Bool} {rf : Bool} {A : Env g.params → Nat} {fi : Env g.params → Bool}
    {D : UInt64 → Prop} {pool : Bytes.LiteralPool}
    (source : FunSpec m g idx F pf rf A fi D pool) : FunSpec n g idx F pf rf A fi D pool := by
  obtain ⟨plain, depth, fn, lookup, arity⟩ := source
  refine ⟨fun h => eq.potentialEntry (plain h), fun h d hd => eq.potentialEntry (depth h d hd), ?_⟩
  have frame := congrArg (fun fs => fs[idx]?) eq.frames
  simp only [List.getElem?_map, lookup, Option.map_some] at frame
  cases found : n.funcs[idx]? with
  | none => simp [found] at frame
  | some f =>
    rw [found, Option.map_some] at frame
    exact ⟨f, rfl, (congrArg Wasm.Function.numParams (Option.some.inj frame)).trans arity⟩

theorem calls {S : List Sig} {funs : Funs S} {flags : Flags S} {bounds : Nat → Bounds S}
    {fits : Nat → Fits S} {pool : Bytes.LiteralPool}
    (source : Verified.Calls m funs flags bounds fits pool) :
    Verified.Calls n funs flags bounds fits pool :=
  fun f d => eq.funSpec (source f d)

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
private theorem codeForms {decls : Spec.LocalDecls} {data : Spec.Bytes} {fs : List Wasm.Function}
    (items : Spec.Items (Spec.Sized (Spec.CodeBodyFor decls)) data fs) :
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
theorem formsOfModuleBytes {decls : Encoding.Spec.LocalDecls} {m : Module}
    {data : Encoding.Spec.Bytes} (h : Encoding.Spec.ModuleBytesFor decls data m) :
    ∀ f ∈ m.funcs, Encoding.checkProgramForm f.body = true := by
  cases h with
  | intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ codes _ =>
    cases codes with
    | intro _ _ _ _ vec =>
      cases vec with
      | intro _ _ _ _ items => exact codeForms items

theorem formsOfEncoding {m : Module} {bytes : ByteArray}
    (ok : Encoding.encode m = .ok bytes) :
    ∀ f ∈ m.funcs, Encoding.checkProgramForm f.body = true :=
  formsOfModuleBytes (Encoding.encode_correct m bytes ok)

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
