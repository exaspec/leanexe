module

public import DirectX86.Stack
public import DirectX86.SelectBody

@[expose] public section

open Wasm

namespace LeanExe.X86.Native

variable {B : Type} [TextBuffer B]

def branch (f : Frame) (base : Nat) (stack : Stack) (t : Target) : Emit B Unit := do
  let tail ← consume base stack t.carried
  unless t.height ≤ tail.length do throw "branch into a deeper frame"
  -- Move in increasing slot order. The destination is below the source.
  for j in [:t.carried.length] do
    moveSlot (f.locals.length+t.height+j) (f.locals.length+tail.length+j)
  jump t.label

def exitIfZero (f : Frame) (base : Nat) (stack : Stack) (label : Label) : Emit B Stack := do
  let tail ← consume base stack [.i32]
  loadA (f.locals.length+tail.length)
  raw [0x85,0xc0]
  jcc 4 label
  return tail

def checkEnd (expected : Stack) (actual : Option Stack) : Emit B Unit := do
  if actual.any (· != expected) then
    throw s!"stack at end: expected {repr expected}, got {repr actual}"

def checkBlock (pa ra : Nat) (ps rs : Stack) : Emit B Unit := do
  unless pa == 0 && ps.isEmpty && ra == rs.length && ra ≤ 1 do
    throw "block signature outside the LeanExe profile"

/-- The nesting limit only decreases on entry to a construct. Straight
sequences use an iterative pass. Each label records the stack it accepts. -/
def sequence (m : Module) (f : Frame) : Nat → List Target → Stack → Program → Emit B (Option Stack)
  | 0, _, _, _ => throw "construct nesting limit"
  | depth+1, targets, initial, body => do
    let mut stack := initial
    let base := initial.length
    for i in body do
      match i with
      | .unreachable => fault f 1; return none
      | .ret =>
        branch f base stack ⟨f.returned, 0, f.results.reverse⟩
        return none
      | .br n =>
        let some t := targets[n]? | throw s!"unknown branch label {n}"
        branch f base stack t
        return none
      | .br_if n =>
        let some t := targets[n]? | throw s!"unknown conditional label {n}"
        let done ← fresh
        stack ← exitIfZero f base stack done
        branch f base stack t
        mark done
      | .block pa ra code ps rs | .loop pa ra code ps rs =>
        checkBlock pa ra ps rs
        let loop := if let .loop .. := i then true else false
        let target ← fresh
        let carried := if loop then [] else rs.reverse
        if loop then mark target
        let inner := Target.mk target stack.length carried :: targets
        let endStack ← sequence m f depth inner stack code
        if !loop then mark target
        stack := rs.reverse ++ stack
        checkEnd stack endStack
      | .iff pa ra yes no ps rs =>
        checkBlock pa ra ps rs
        let alt ← fresh
        let done ← fresh
        stack ← exitIfZero f base stack alt
        let inner := Target.mk done stack.length rs.reverse :: targets
        let expected := rs.reverse ++ stack
        checkEnd expected (← sequence m f depth inner stack yes)
        jump done
        mark alt
        checkEnd expected (← sequence m f depth inner stack no)
        mark done
        stack := expected
      | _ => stack ← plain m f base stack i
    return some stack

def compileFunction (m : Module) (index : Nat) (fn : Function) (depth : Nat) : Emit B Unit := do
  mark index
  let plan := selected m index fn.numParams
  -- A register tree reads only parameters. Keep the original local
  -- types for validation and reserve the full declared capacity.
  let f ← enter (if plan.isSome then { fn with locals := [] } else fn)
  let top : Target := ⟨f.returned, 0, fn.results.reverse⟩
  if let some t := plan then
    -- Enforce the same type and label checks, including for scratch locals.
    let typed := { f with locals := fn.params ++ fn.locals }
    let (endStack, _) ← (sequence (B := B) m typed depth [top] [] fn.body).run {}
    let _ ← slot typed.locals.length
    checkEnd top.carried endStack
    return ← registerBody f t
  checkEnd top.carried (← sequence m f depth [top] [] fn.body)
  leave f

end LeanExe.X86.Native
