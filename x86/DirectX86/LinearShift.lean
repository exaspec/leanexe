module

public import DirectX86.VariableShift
public import DirectX86.LinearOps

/-! From a variable shift on the Wasm stack to the exact machine bytes,
preserving the parameters and the live words below the operands. -/

@[expose] public section

open X86 X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Native

def ShiftKind.checked (s : ShiftKind) (i : Nat) : Bool :=
  let code := (pairBytes s.bytes i).map UInt8.toBitVec
  8*(i+2) < 2^31 && code.length == 27 &&
    matchesOp code 0 8 (load .rax (disp i)) &&
    matchesOp code 8 8 (load .rcx (disp (i+1))) &&
    matchesOp code 16 3 s.instr &&
    matchesOp code 19 8 (store (disp i))

theorem ShiftKind.plain_eq (s : ShiftKind) (m : Wasm.Module) (f : Frame) (base : Nat) (t : Stack) :
    plain m f base t s.op = numeric f base t (bin .i64 .i64 s.bytes) := by
  cases s <;> rfl

theorem Segment.shift {c : Context} {i : Nat} (s : ShiftKind) (a : Point)
    (base : c.base ≤ a.types.length) (dst : c.f.locals.length + a.types.length = i)
    (room : i+1 < c.n) (ok : s.checked i = true) :
    Segment c (operands a i) (a.push i (s.eval (a.words i) (a.words (i+1))))
      [s.op] (pairBytes s.bytes i) (i+2) 4 := by
  simp only [ShiftKind.checked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨fits, len⟩, left⟩, right⟩, alu⟩, save⟩ := ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases s <;> simp [straight, ShiftKind.op]
  · intro b rest
    have step := emitPair s.bytes c.f c.base a.types b base dst fits
    rw [← s.plain_eq c.m] at step
    exact plain_cons rest step
  · intro α fuel st env rest
    cases s <;> simp only [List.singleton_append, operands, Point.source, Point.push,
      Wasm.exec, ShiftKind.op, Wasm.execOne.eq_def, ShiftKind.eval]
  · exact Interval.of_computes (computePair (fn := s.apply) len left right alu save
      s.shift (s.correct _ _)) room

theorem Linear.shift (m : Wasm.Module) {k n h : Nat} (s : ShiftKind) (room : k+h+1 < n)
    (ok : s.checked (k+h) = true) :
    Advances m k n (h+2) (h+1) [s.op] (pairBytes s.bytes (k+h)) (k+h+2) 4 := by
  intro ws
  refine ⟨put ws (k+h) (s.eval (ws (k+h)) (ws (k+h+1))), ?_⟩
  rw [arguments_keep (Nat.le_add_right _ _), ← push]
  have step := Segment.shift (c := callee m k n ws) s (point k h ws)
    (Nat.zero_le _) (by simp [callee, point]) room ok
  have eq : operands (point k h ws) (k+h) = point k (h+2) ws := by
    simp [operands, point, values, List.replicate_succ, Nat.add_assoc]
  rw [eq] at step
  exact step.flow

#print axioms Segment.shift
#print axioms Linear.shift

end LeanExe.X86.Slot
