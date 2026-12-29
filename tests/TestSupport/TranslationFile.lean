module

public import TestSupport.Scale

@[expose] public section

open Wasm LeanExe.Optimization

namespace Translation

def Single (m n : Module) (name : String) (p q : Program) : Prop :=
  ∃ (i : Nat) (f : Wasm.Function),
    m.exports.filter (fun e => e.name == name || e.funcIdx == i + m.imports.length) =
      [{ name, funcIdx := i + m.imports.length }] ∧
    m.funcs[i]? = some f ∧ f.body = p ∧ p ≠ q ∧
    n = { m with funcs := m.funcs.set i { f with body := q } }

def slot (m : Module) (name : String) : Nat :=
  ((m.exports.find? (·.name == name)).map (·.funcIdx)).getD 0 - m.imports.length

theorem single {m : Module} {name : String} {p q : Program} (h : Context.Same m p q) (i : Nat)
    (entry : m.exports.filter (fun e => e.name == name || e.funcIdx == i + m.imports.length) =
      [{ name, funcIdx := i + m.imports.length }])
    (hi : i < m.funcs.length)
    (before : m.funcs[i].body = p)
    (encoded : (Encoding.programInto p []).isSome)
    (different : Encoding.programInto p [] ≠ Encoding.programInto q [])
    (unique : ∀ j ∈ List.range m.funcs.length, i ≠ j →
      Encoding.programInto m.funcs[j]!.body [] ≠ Encoding.programInto p []) :
    Single m (Context.result (replace h)) name p q := by
  refine ⟨i, m.funcs[i], entry, List.getElem?_eq_getElem hi, before,
    fun e => different (by rw [e]), ?_⟩
  unfold Context.result Change.rewriteBodies
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_map, List.getElem_set]
  by_cases e : i = j
  · subst j
    have ok : (replace h p).val = q := by
      unfold replace
      split
      · rename_i e
        simp [e] at encoded
      · rename_i bytes e
        rw [dite_eq_left e]
    simp only [↓reduceIte, Change.rewriteFunction]
    congr 1
    exact (congrArg (fun r => (replace h r).val) before).trans ok
  · have lt : j < m.funcs.length := by simpa using hj
    have ne := unique j (List.mem_range.mpr lt) e
    rw [getElem!_pos m.funcs j lt] at ne
    have same : (replace h m.funcs[j].body).val = m.funcs[j].body := by
      unfold replace
      split
      · rfl
      · rename_i bytes eq
        rw [dite_eq_right (fun a => ne (eq.trans a.symm))]
    simp only [e, ↓reduceIte, Change.rewriteFunction]
    exact congrArg (fun r => { m.funcs[j] with body := r }) same

namespace Step

variable {m : Module} {p q r s t u : Program}
  {a b : Nat} {pt rt : List ValueType}

theorem block (body : Context.Same m p q) (tail : Context.Same m t u) :
    Context.Same m (.block a b p pt rt :: t) (.block a b q pt rt :: u) := by
  intro fuel
  refine Sim.cons ?_ (tail fuel)
  cases fuel with
  | zero => exact SimOne.zero _ _ _ _
  | succ f => exact Sim.block (body f) _ _ _ _

theorem loop (body : Context.Same m p q) (tail : Context.Same m t u) :
    Context.Same m (.loop a b p pt rt :: t) (.loop a b q pt rt :: u) := by
  intro fuel
  refine Sim.cons ?_ (tail fuel)
  induction fuel with
  | zero => exact SimOne.zero _ _ _ _
  | succ f ih => exact Sim.loop (body f) _ _ _ _ ih

theorem branch (yes : Context.Same m p q) (no : Context.Same m r s) (tail : Context.Same m t u) :
    Context.Same m (.iff a b p r pt rt :: t) (.iff a b q s pt rt :: u) := by
  intro fuel
  refine Sim.cons ?_ (tail fuel)
  cases fuel with
  | zero => exact SimOne.zero _ _ _ _
  | succ f => exact Sim.iff (yes f) (no f) _ _ _ _

theorem multiply {x : Nat} {c k : UInt64}
    (h : c.toNat = 2 ^ (k.toNat % 64) + 1) (tail : Context.Same m p q) :
    Context.Same m (.localGet x :: .constI64 c :: .mulI64 :: p)
      (.localGet x :: .constI64 k :: .shlI64 :: .localGet x :: .addI64 :: q) := by
  intro f σ st s env
  exact (keep (keep (keep tail)) f st s env).trans (scaled m false x c k h q f st s env)

def coefficient (k : UInt64) := (2 ^ (k.toNat % 64) + 1 : Nat).toUInt64

theorem call {id x : Nat} {k d : UInt64}
    (internal : m.imports[id]? = none)
    (callee : m.funcs[id - m.imports.length]? =
      some (IntegerCalls.direct (coefficient k) d m.funcs[id - m.imports.length]!.locals
        m.funcs[id - m.imports.length]!.typeIdx))
    (h : (coefficient k).toNat = 2 ^ (k.toNat % 64) + 1) (tail : Context.Same m p q) :
    Context.Same m (.localGet x :: .call id :: p)
      (.localGet x :: Specialize.one [.constI64 k] :: .shlI64 :: .localGet x ::
        .addI64 :: .constI64 d :: .addI64 :: q) := by
  intro f σ st s env
  exact (keep (keep tail) f st s env).trans (called internal callee h x q f st s env)

end Step

macro "prove_scale_add" : tactic =>
  `(tactic| repeat' first
    | exact Context.refl _ _
    | refine Translation.Step.multiply rfl ?_
    | refine Translation.Step.call rfl rfl rfl ?_
    | apply Translation.keep
    | apply Translation.Step.block
    | apply Translation.Step.loop
    | apply Translation.Step.branch)

#print axioms single
#print axioms Step.block
#print axioms Step.loop
#print axioms Step.branch
#print axioms Step.multiply
#print axioms Step.call

end Translation
