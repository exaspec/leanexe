module

public import X86Demo.Compiler

@[expose] public section

/-! A total conditional over word expressions. An unsigned comparison
cannot in general use the sign of the difference alone. -/

open X86 X86.Demo

namespace LeanExe.X86

/-- The high bit is the borrow out of the subtraction. When the top
bits differ, the larger operand has its top bit set. When they agree,
the subtraction is within the signed range. -/
theorem borrow_bit (x y : BitVec 64) :
    ((~~~x &&& y) ||| (~~~(x ^^^ y) &&& (x - y))).msb = true ↔ x.toNat < y.toNat := by
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, BitVec.msb_xor]
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.msb_eq_false_iff_two_mul_lt] at hx hy ⊢ <;>
    omega

def chooseLT (x y yes no : Expr) : Expr :=
  let test := Expr.bin .or (.bin .and (.un .not x) y)
    (.bin .and (.un .not (.bin .xor x y)) (.bin .sub x y))
  .selectNegative test yes no

theorem chooseLT_eval (x y yes no : Expr) :
    (chooseLT x y yes no).eval =
      if x.eval.toUInt64 < y.eval.toUInt64 then yes.eval else no.eval := by
  unfold chooseLT
  rw [Expr.eval]
  have h := borrow_bit x.eval.toBitVec y.eval.toBitVec
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

#print axioms chooseLT_eval

end LeanExe.X86
