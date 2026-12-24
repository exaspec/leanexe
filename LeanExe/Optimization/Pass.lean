module

public import LeanExe.Base
public import Interpreter.Wasm.Syntax

@[expose] public section

/-! A partial Wasm-to-Wasm transformation. Each pass chooses a relation
between its input and output. A failed match stops the pipeline. -/

namespace LeanExe.Optimization

open Wasm

abbrev Contract := Module → Module → Prop

/-- The proof travels with a successful result and erases at runtime. -/
structure Pass (R : Contract) where
  apply : (input : Module) → Except String { output : Module // R input output }

namespace Pass

variable {R S T : Contract}

/-- Expose the transformed module to a file writer or native backend. -/
def run (p : Pass R) (input : Module) : Except String Module :=
  (p.apply input).map Subtype.val

theorem sound (p : Pass R) {input output : Module} (h : p.run input = .ok output) :
    R input output := by
  unfold run at h
  cases step : p.apply input with
  | error message => simp [step, Except.map] at h
  | ok out =>
    simp only [step, Except.map, Except.ok.injEq] at h
    exact h ▸ out.property

/-- Collapse the intermediate contract only with an explicit proof. -/
def compose (p : Pass R) (q : Pass S)
    (combine : ∀ {a b c}, R a b → S b c → T a c) : Pass T where
  apply input := do
    let mid ← p.apply input
    let out ← q.apply mid.val
    return ⟨out.val, combine mid.property out.property⟩

/-- Keep the intermediate module in the proposition. For example, an
allocation rewrite may change the final store even when the following
entry extraction preserves every execution of the rewritten entry. -/
def followedBy (p : Pass R) (q : Pass S) :
    Pass (fun input output => ∃ mid, R input mid ∧ S mid output) :=
  p.compose q (fun {_ mid _} left right => ⟨mid, left, right⟩)

end Pass
end LeanExe.Optimization
