module

public import TestSupport.TranslationFile

@[expose] public section

open Wasm LeanExe.Optimization Verified.Memory

namespace Translation

inductive Scale (m : Module) : Program → Program → Prop where
  | same (p : Program) : Scale m p p
  | keep {p q : Program} {i : Instruction} (tail : Scale m p q) : Scale m (i :: p) (i :: q)
  | block {a b : Nat} {pt rt : List ValueType} {p q t u : Program}
      (body : Scale m p q) (tail : Scale m t u) :
      Scale m (.block a b p pt rt :: t) (.block a b q pt rt :: u)
  | loop {a b : Nat} {pt rt : List ValueType} {p q t u : Program}
      (body : Scale m p q) (tail : Scale m t u) :
      Scale m (.loop a b p pt rt :: t) (.loop a b q pt rt :: u)
  | branch {a b : Nat} {pt rt : List ValueType} {p q r s t u : Program}
      (yes : Scale m p q) (no : Scale m r s) (tail : Scale m t u) :
      Scale m (.iff a b p r pt rt :: t) (.iff a b q s pt rt :: u)
  | multiply {x : Nat} {c k : UInt64} {p q : Program}
      (coefficient : c.toNat = 2 ^ (k.toNat % 64) + 1) (tail : Scale m p q) :
      Scale m (.localGet x :: .constI64 c :: .mulI64 :: p)
        (.localGet x :: .constI64 k :: .shlI64 :: .localGet x :: .addI64 :: q)
  | call {id x : Nat} {k d : UInt64} {p q : Program}
      (internal : m.imports[id]? = none)
      (callee : m.funcs[id - m.imports.length]? =
        some (IntegerCalls.direct (Step.coefficient k) d m.funcs[id - m.imports.length]!.locals
          m.funcs[id - m.imports.length]!.typeIdx))
      (coefficient : (Step.coefficient k).toNat = 2 ^ (k.toNat % 64) + 1) (tail : Scale m p q) :
      Scale m (.localGet x :: .call id :: p)
        (.localGet x :: Specialize.one [.constI64 k] :: .shlI64 :: .localGet x ::
          .addI64 :: .constI64 d :: .addI64 :: q)

variable {m n dest : Module} {p q : Program} {name rule : String}

theorem Scale.correct (edit : Scale m p q) : Context.Same m p q := by
  induction edit with
  | same p => exact Context.refl _ _
  | keep _ ih => exact Translation.keep ih
  | block _ _ body tail => exact Step.block body tail
  | loop _ _ body tail => exact Step.loop body tail
  | branch _ _ _ yes no tail => exact Step.branch yes no tail
  | multiply h _ ih => exact Step.multiply h ih
  | call internal callee h _ ih => exact Step.call internal callee h ih

macro "prove_chain_scale" : tactic =>
  `(tactic| repeat' first
    | exact Translation.Scale.same _
    | refine Translation.Scale.multiply rfl ?_
    | refine Translation.Scale.call rfl rfl rfl ?_
    | apply Translation.Scale.keep
    | apply Translation.Scale.block
    | apply Translation.Scale.loop
    | apply Translation.Scale.branch)

def loopBody (m : Module) (p : Program) :=
  ((Context.chain (IntegerLoops.edit m) (foldIntervals m)) p).val

inductive Applies (m : Module) : String → Program → Program → Prop where
  | loops {p q : Program} {bytes : List UInt8}
      (a : Encoding.programInto (loopBody m p) [] = some bytes)
      (b : Encoding.programInto q [] = some bytes) : Applies m "loop-length" p q
  | scale {p q : Program} (edit : Scale m p q) : Applies m "scale-add" p q

theorem Applies.correct (edit : Applies m rule p q) : Context.Same m p q := by
  cases edit with
  | loops a b => exact Translation.loops a b
  | scale e => exact e.correct

structure Transition (m n : Module) (name rule : String) : Prop where
  scope : ∃ p q, Single m n name p q ∧ Applies m rule p q
  typed : Encoding.Spec.Validity.Module n
  equivalent : Equivalent m n

theorem transition (edit : Applies m rule p q) (i : Nat)
    (entry : m.exports.filter (fun e => e.name == name || e.funcIdx == i + m.imports.length) =
      [{ name, funcIdx := i + m.imports.length }])
    (hi : i < m.funcs.length)
    (before : m.funcs[i].body = p)
    (encoded : (Encoding.programInto p []).isSome)
    (different : Encoding.programInto p [] ≠ Encoding.programInto q [])
    (unique : ∀ j ∈ List.range m.funcs.length, i ≠ j →
      Encoding.programInto m.funcs[j]!.body [] ≠ Encoding.programInto p [])
    (forms : (update m name q).funcs.all (fun f => Encoding.checkProgramForm f.body) = true)
    (typed : Encoding.Spec.Validity.Module (update m name q)) :
    Transition m (update m name q) name rule := by
  have h := single edit.correct rfl i entry hi before encoded different unique
  rw [← h.eq rfl] at forms typed ⊢
  exact ⟨⟨p, q, h, edit⟩, typed, Context.correct _ (List.all_eq_true.mp forms)⟩

inductive Chain : Module → Module → List (String × String) → Prop where
  | nil {m : Module} : Chain m m []
  | cons {m n dest : Module} {name rule : String} {rest : List (String × String)} (step : Transition m n name rule) (tail : Chain n dest rest) :
      Chain m dest ((name, rule) :: rest)

variable {steps : List (String × String)}

theorem Chain.equivalent (path : Chain m n steps) : Equivalent m n := by
  induction path with
  | nil => exact Equivalent.refl _
  | cons step _ ih => exact step.equivalent.trans ih

theorem Chain.file {src : Module} {input output : ByteArray}
    (checked : Artifact src m input) (path : Chain m dest steps)
    (limit : ∀ f ∈ src.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode dest = .ok output) : Artifact src dest output := by
  have eq := checked.equivalent.trans path.equivalent
  exact ⟨eq, bytes, Encoding.decode_encode _ _ (localsOfEquivalent eq limit) bytes⟩

#print axioms Scale.correct
#print axioms Applies.correct
#print axioms transition
#print axioms Chain.equivalent
#print axioms Chain.file

end Translation
