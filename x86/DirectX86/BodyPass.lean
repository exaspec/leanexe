module

public import DirectX86.FunctionPass
public import DirectX86.Stage

/-! Recover the actual frame, body and continuation of a successfully
compiled stack function. This is a compiler equation even when a
semantic proof of the complete function is unavailable. -/

@[expose] public section

namespace LeanExe.X86.Native

def returnsTo (f : Frame) (fn : Wasm.Function) : Target :=
  ⟨f.returned, 0, fn.results.reverse⟩

def StackBody (m : Wasm.Module) (index : Nat) (fn : Wasm.Function) (depth : Nat)
    (a c : Builder) : Prop :=
  ∃ marked f entered after endStack checked,
    (mark index).run a = .ok ((), marked) ∧
    (enter fn).run marked = .ok (f, entered) ∧
    (sequence m f depth [returnsTo f fn] [] fn.body).run entered = .ok (endStack, after) ∧
    (checkEnd fn.results.reverse endStack).run after = .ok ((), checked) ∧
    (leave f).run checked = .ok ((), c)

variable {m : Wasm.Module} {fn : Wasm.Function} {index depth : Nat} {a c : Builder}

theorem stack_body (h : (compileFunction m index fn depth).run a = .ok ((), c))
    (stack : selected m index fn.numParams = none) :
    StackBody m index fn depth a c := by
  simp only [compileFunction, stack, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, marked, label, h⟩ := build_bind h
  obtain ⟨f, entered, frame, h⟩ := build_bind h
  obtain ⟨endStack, after, body, h⟩ := build_bind h
  obtain ⟨_, checked, valid, done⟩ := build_bind h
  exact ⟨marked, f, entered, after, endStack, checked, label, frame, body, valid, done⟩

def RegisterBody (m : Wasm.Module) (index : Nat) (fn : Wasm.Function) (depth : Nat)
    (t : Runtime.Tree fn.numParams) (a c : Builder) : Prop :=
  ∃ marked f entered after endStack,
    (mark index).run a = .ok ((), marked) ∧
    (enter {fn with locals := []}).run marked = .ok (f, entered) ∧
    let typed := {f with locals := fn.params ++ fn.locals}
    (sequence m typed depth [returnsTo f fn] [] fn.body).run {} = .ok (endStack, after) ∧
    (do let _ ← slot typed.locals.length
        checkEnd fn.results.reverse endStack
        registerBody f t).run entered = .ok ((), c)

theorem register_body {t : Runtime.Tree fn.numParams}
    (h : (compileFunction m index fn depth).run a = .ok ((), c))
    (reg : selected m index fn.numParams = some t) :
    RegisterBody m index fn depth t a c := by
  simp only [compileFunction, reg, Option.isSome_some, ↓reduceIte] at h
  obtain ⟨_, marked, label, h⟩ := build_bind h
  obtain ⟨f, entered, frame, h⟩ := build_bind h
  let typed := {f with locals := fn.params ++ fn.locals}
  let run := (sequence m typed depth [returnsTo f fn] [] fn.body).run {}
  change (do
    let (endStack, _) ← run
    let _ ← slot typed.locals.length
    checkEnd fn.results.reverse endStack
    registerBody f t : Build Unit).run entered = _ at h
  cases eq : run with
  | error msg => rw [eq] at h; contradiction
  | ok z =>
    obtain ⟨endStack, after⟩ := z
    rw [eq] at h
    exact ⟨marked, f, entered, after, endStack, label, frame, eq, h⟩

#print axioms stack_body
#print axioms register_body

end LeanExe.X86.Native
