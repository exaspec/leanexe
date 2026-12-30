module

public import LeanExe.Base
public import Interpreter.Wasm.Syntax

@[expose] public section

/-! Map ordinary direct calls in the structured control instructions
emitted by LeanExe. This is a building block for a candidate rewrite.
The pass must separately justify the new callees, including their types. -/

namespace LeanExe.Optimization

open Wasm

mutual
  def mapDirectCall (index : Nat → Nat) : Instruction → Instruction
    | .call k => .call (index k)
    | .block p r body pt rt => .block p r (mapDirectCalls index body) pt rt
    | .loop p r body pt rt => .loop p r (mapDirectCalls index body) pt rt
    | .iff p r yes no pt rt => .iff p r (mapDirectCalls index yes) (mapDirectCalls index no) pt rt
    | other => other

  def mapDirectCalls (index : Nat → Nat) : Program → Program
    | [] => []
    | head :: tail => mapDirectCall index head :: mapDirectCalls index tail
end

end LeanExe.Optimization
