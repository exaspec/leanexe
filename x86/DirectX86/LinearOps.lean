module

public import DirectX86.LinearState

/-! All-input transfer rules for the word stack. -/

@[expose] public section

open X86.Demo
namespace LeanExe.X86.Slot.Linear

variable (m : Wasm.Module) {k n h i : Nat}

theorem get (lt : i < k) (room : k+h < n) (fits : 8*(k+h+1) < 2^31)
    (enc : checkFill ((pushLocal i (k+h)).map UInt8.toBitVec) 0 (k+h) (.localWord i) = true) :
    Advances m k n h (h+1) [.localGet i] (pushLocal i (k+h)) (k+h+1) 2 := by
  intro ws
  have step := Segment.localGet (c := callee m k n ws) (a := point k h ws)
    (i := i) (by simp [callee, lt]) (by simp [Point.source, callee, Wasm.Locals.get,
      point, arguments, lt]) (by simp [callee, point]) room fits enc
  refine ⟨put ws (k+h) (ws i), ?_⟩
  rw [arguments_keep (Nat.le_add_right _ _), ← push]
  exact step.flow

theorem lit (x : UInt64) (room : k+h < n) (fits : 8*(k+h+1) < 2^31)
    (enc : checkFill ((pushLiteral x (k+h)).map UInt8.toBitVec) 0 (k+h) (.literal x) = true) :
    Advances m k n h (h+1) [.constI64 x] (pushLiteral x (k+h)) (k+h+1) 2 := by
  intro ws
  refine ⟨put ws (k+h) x, ?_⟩
  rw [arguments_keep (Nat.le_add_right _ _), ← push]
  exact (Segment.literal (c := callee m k n ws) (a := point k h ws)
    x (by simp [callee, point]) room fits enc).flow

theorem bin (op : BinOp) (room : k+h+1 < n) (enc : verified op (k+h) = true) :
    Advances m k n (h+2) (h+1) [source op] (block op (k+h)) (k+h+2) 4 := by
  intro ws
  refine ⟨put ws (k+h) (result op (ws (k+h)) (ws (k+h+1))), ?_⟩
  rw [arguments_keep (Nat.le_add_right _ _), ← push]
  have step := Segment.binary (c := callee m k n ws) op (point k h ws)
    (Nat.zero_le _) (by simp [callee, point]) room enc
  have eq : operands (point k h ws) (k+h) = point k (h+2) ws := by
    simp [operands, point, values, List.replicate_succ, Nat.add_assoc]
  rw [eq] at step
  exact step.flow

theorem write (tee : Bool) (lt : i < k) (room : k+h < n) (fits : 8*(k+h+1) < 2^31)
    (enc : checkFill ((pushLocal (k+h) i).map UInt8.toBitVec) 0 i (.localWord (k+h)) = true) :
    Advances m k n (h+1) (if tee then h+1 else h)
      [if tee then .localTee i else .localSet i] (pushLocal (k+h) i) (k+h+1) 2 := by
  intro ws
  refine ⟨put ws i (ws (k+h)), ?_⟩
  have eq : (point k h ws).top (k+h) = point k (h+1) ws := by
    simp [Point.top, point, values, List.replicate_succ]
  rw [← written tee lt, ← eq]
  apply Flow.write tee (by simp [callee, lt]) (Nat.zero_le _) (by simp [callee, point]) room fits _ enc
  simp only [Point.source, Point.top, callee, Wasm.Locals.set?, arguments_put,
    show (arguments k ws).length = k by simp [arguments], ite_eq_left lt, point]

#print axioms get
#print axioms lit
#print axioms bin
#print axioms write

end LeanExe.X86.Slot.Linear
