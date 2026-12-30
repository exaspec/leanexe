module

public import LeanExe.Optimization.ArrayRange

@[expose] public section

namespace LeanExe.Optimization.IntegerLoops

open Wasm

def stable (i : Nat) : (op : Instruction) → Option (PLift (Stable.Op i op))
  | .eqz => some ⟨by stable_plain⟩
  | .eqI64 => some ⟨by stable_plain⟩
  | .neI64 => some ⟨by stable_plain⟩
  | .leSI64 => some ⟨by stable_plain⟩
  | .subI64 => some ⟨by stable_plain⟩
  | .mulI64 => some ⟨by stable_plain⟩
  | .remUI64 => some ⟨by stable_plain⟩
  | .orI64 => some ⟨by stable_plain⟩
  | .xorI64 => some ⟨by stable_plain⟩
  | _ => none

def readOnly (m : Module) : (op : Instruction) → Option (PLift (ReadOnly.Op m op))
  | .eqI64 => some ⟨by read_only_op⟩
  | .leSI64 => some ⟨by read_only_op⟩
  | .orI64 => some ⟨by read_only_op⟩
  | .xorI64 => some ⟨by read_only_op⟩
  | _ => none

def checks (m : Module) : ArrayRange.Checks m where
  readOnly := ReadOnly.inspectWith .unchanged m (readOnly m) 12
  stable i := Stable.inspectWith false i (stable i) 8

def edit (m : Module) := Context.walk (ArrayRange.rule m (checks m))

end LeanExe.Optimization.IntegerLoops
