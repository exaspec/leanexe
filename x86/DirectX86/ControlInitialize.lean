module

public import DirectX86.ControlActive
public import DirectX86.ControlPacked

/-! Validate the bytes for each zeroing store and execute those stores
without disturbing the incoming vector, frame registers or budget. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Loop

def localStart (k l : Nat) := 15*k + 18*l

def checkZero (text : List Byte) (k : Nat) : Nat → Bool
  | 0 => true
  | l+1 =>
    let bytes := pushLiteral 0 (k+l)
    checkZero text k l && checkFill (bytes.map UInt8.toBitVec) 0 (k+l) (.literal 0) &&
      sliceOK text (localStart k l) bytes

theorem Active.zero {X : Setting} {a b : IntRegs} {v w : MachineView}
    {start k n l : Nat} {text : List Byte} {bp low p balance : U64} {ws : Words}
    (atB : Active X a v start n text bp low p balance ws (15*k) b w)
    (ct : Context X a start n text bp low p)
    (fits : k+l ≤ n) (checked : checkZero text k l = true) :
    Path X (Active X a v start n text bp low p balance (zeroLocals ws k l) (localStart k l)) b w := by
  induction l with
  | zero => exact .done atB
  | succ l ih =>
    simp only [checkZero, Bool.and_eq_true] at checked
    obtain ⟨⟨prev, ok⟩, bytes⟩ := checked
    refine (ih (by omega) prev).bind ?_
    intro c u active
    have zero : Interval n (zeroLocals ws k l) (zeroLocals ws k (l+1)) (pushLiteral 0 (k+l)) 2 :=
      Interval.fill (arg := .literal 0) trivial (by omega) ok rfl
    have pc : localStart k (l+1) = localStart k l + (pushLiteral 0 (k+l)).length := by
      rw [show (pushLiteral 0 (k+l)).length = 18 from rfl]
      unfold localStart
      omega
    rw [pc]
    exact active.advance ct zero bytes

#print axioms Active.zero

end LeanExe.X86.Native.Control
