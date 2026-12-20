module

public import DirectX86.LinearShift
public import DirectX86.LinearSkip

/-! Recover a stack effect, exact body and instruction count from an
ordinary Wasm instruction. Reject underflow and out-of-frame operands. -/

@[expose] public section

open X86.Demo
namespace LeanExe.X86.Slot.Linear

inductive Op where
  | nop
  | drop
  | read (i : Nat)
  | lit (x : UInt64)
  | write (tee : Bool) (i : Nat)
  | bin (op : BinOp)
  | shift (s : ShiftKind)

def Op.instr : Op → Wasm.Instruction
  | .nop => .nop
  | .drop => .drop
  | .read i => .localGet i
  | .lit x => .constI64 x
  | .write tee i => if tee then .localTee i else .localSet i
  | .bin op => source op
  | .shift s => s.op

def parse : Wasm.Instruction → Option Op
  | .nop => some .nop
  | .drop => some .drop
  | .localGet i => some (.read i)
  | .constI64 x => some (.lit x)
  | .localSet i => some (.write false i)
  | .localTee i => some (.write true i)
  | .addI64 => some (.bin .add)
  | .subI64 => some (.bin .sub)
  | .mulI64 => some (.bin .mul)
  | .andI64 => some (.bin .and)
  | .orI64 => some (.bin .or)
  | .xorI64 => some (.bin .xor)
  | .shlI64 => some (.shift .left)
  | .shrUI64 => some (.shift .logical)
  | .shrSI64 => some (.shift .signed)
  | _ => none

theorem parsed {i : Wasm.Instruction} {op : Op} (h : parse i = some op) :
    op.instr = i := by
  unfold parse at h
  split at h <;> cases h <;> rfl

structure Effect where
  height : Nat
  code : List UInt8
  peak : Nat
  steps : Nat
  deriving DecidableEq

def check (k n : Nat) : Op → Nat → Option Effect
  | .nop, h => some ⟨h, [], 0, 0⟩
  | .drop, h+1 => some ⟨h, [], 0, 0⟩
  | .read i, h =>
    let d := k+h
    if i < k && d < n && 8*(d+1) < 2^31 &&
        checkFill ((pushLocal i d).map UInt8.toBitVec) 0 d (.localWord i) then
      some ⟨h+1, pushLocal i d, d+1, 2⟩
    else none
  | .lit x, h =>
    let d := k+h
    if d < n && 8*(d+1) < 2^31 &&
        checkFill ((pushLiteral x d).map UInt8.toBitVec) 0 d (.literal x) then
      some ⟨h+1, pushLiteral x d, d+1, 2⟩
    else none
  | .write tee i, h+1 =>
    let d := k+h
    if i < k && d < n && 8*(d+1) < 2^31 &&
        checkFill ((pushLocal d i).map UInt8.toBitVec) 0 i (.localWord d) then
      some ⟨if tee then h+1 else h, pushLocal d i, d+1, 2⟩
    else none
  | .shift s, h+2 =>
    if k+h+1 < n && s.checked (k+h) then
      some ⟨h+1, pairBytes s.bytes (k+h), k+h+2, 4⟩
    else none
  | .bin op, h+2 =>
    if k+h+1 < n && verified op (k+h) then
      some ⟨h+1, block op (k+h), k+h+2, 4⟩
    else none
  | _, _ => none

theorem check_ok (m : Wasm.Module) {k n h : Nat} {op : Op} {a : Effect}
    (ok : check k n op h = some a) :
    Advances m k n h a.height [op.instr] a.code a.peak a.steps := by
  unfold check at ok
  split at ok <;> try contradiction
  · cases ok; exact nop m k n h
  · cases ok; exact drop m k n _
  all_goals
    try dsimp only at ok
    split at ok <;> try contradiction
    rename_i good
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
  · exact get m good.1.1.1 good.1.1.2 good.1.2 good.2
  · exact lit m _ good.1.1 good.1.2 good.2
  · exact write m _ good.1.1.1 good.1.1.2 good.1.2 good.2
  · exact shift m _ good.1 good.2
  · exact bin m _ good.1 good.2

#print axioms parsed
#print axioms check_ok

end LeanExe.X86.Slot.Linear
