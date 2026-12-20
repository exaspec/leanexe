module

public import DirectX86.ControlReply

/-! Transfer the top operand to the bottom of the operand region before
leaving a scope. The copy is absent when the two slots coincide. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

def carryResult (ws : Words) (k h : Nat) : Words :=
  if h = 0 then ws else put ws k (ws (k+h))

def carryPC (mid h : Nat) := if h = 0 then mid else mid+16

def checkCarry (text : List Byte) (k n mid h : Nat) : Bool :=
  if h = 0 then true else
    let bytes := pushLocal (k+h) k
    k+h < n && checkFill (bytes.map UInt8.toBitVec) 0 k (.localWord (k+h)) &&
      sliceOK text mid bytes

theorem carry_params (ws : Words) (k h : Nat) :
    arguments k (carryResult ws k h) = arguments k ws := by
  unfold carryResult
  split
  · rfl
  · exact Linear.arguments_keep (Nat.le_refl _)

theorem carry_top (ws : Words) (k h : Nat) :
    carryResult ws k h k = ws (k+h) := by
  by_cases zero : h = 0 <;> simp [carryResult, zero, put]

variable {α : Type} {st : Store α} {k h depth : Nat} {ws : Words}

theorem carry_ret :
    Reply k depth st (carryResult ws k h) (.Return st (frame k (h+1) ws).values) := by
  have result : (frame k (h+1) ws).values =
      .i64 (carryResult ws k h k) :: Linear.values k ws h := by rw [carry_top]; rfl
  rw [result]
  exact .ret

theorem carry_break {i : Nat} (valid : i ≤ depth) :
    Reply k depth st (carryResult ws k h) (.Break i st (frame k (h+1) ws)) := by
  have result : frame k (h+1) ws = ⟨arguments k (carryResult ws k h), [],
      .i64 (carryResult ws k h k) :: Linear.values k ws h⟩ := by
    rw [carry_params, carry_top]
    rfl
  rw [result]
  exact .branch valid

theorem Active.carry {X : Setting} {a b : IntRegs} {v w : MachineView}
    {start mid n : Nat} {text : List Byte} {bp low p balance : U64}
    (atB : Active X a v start n text bp low p balance ws mid b w)
    (ct : Context X a start n text bp low p)
    (checked : checkCarry text k n mid h = true) :
    Path X (Active X a v start n text bp low p balance (carryResult ws k h) (carryPC mid h)) b w := by
  by_cases zero : h = 0
  · simp only [carryResult, carryPC, ite_eq_left zero]
    exact .done atB
  simp only [checkCarry, ite_eq_right zero, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨room, ok⟩, bytes⟩ := checked
  have copy : Interval n ws (put ws k (ws (k+h))) (pushLocal (k+h) k) 2 :=
    Interval.fill (arg := .localWord (k+h)) room (by omega) ok rfl
  simp only [carryResult, carryPC, ite_eq_right zero]
  exact atB.advance ct copy bytes

#print axioms carry_ret
#print axioms carry_break
#print axioms Active.carry

end LeanExe.X86.Native.Control
