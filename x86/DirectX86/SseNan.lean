module

public import DirectX86.SsePack

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

theorem above_bit (x : Bits n) (b : Bool) {i k : Nat} (lt : i < k) :
    x.setBit i b >>> k = x >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight]
  by_cases h : k + j < n
  · rw [set _ _ _ _ h,ite_eq_right (by omega)]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega),BitVec.getLsbD_of_ge _ _ (by omega)]

theorem quiet_nan (x : Value w) (e : exponent x = top w) :
    nan (Ieee.quiet (format w) x : Value w) = true := by
  have small : precision w - 1 < precision w := by cases w <;> decide
  have fits : precision w - 1 < width w := by cases w <;> decide
  have bit := set x (precision w - 1) (precision w - 1) true fits
  rw [ite_eq_left rfl] at bit
  rw [nan,Bool.and_eq_true]
  constructor
  · apply beq_iff_eq.mpr
    unfold exponent
    rw [← field]
    unfold Ieee.quiet Bits.field Bits.slice
    rw [above_bit x true small]
    exact (field x _ _).trans e
  · apply bne_iff_ne.mpr
    intro bad
    have clear : (x.setBit (precision w - 1) true).setWidth (precision w) = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth]
      exact bad
    have zero := congrArg (fun v => BitVec.getLsbD v (precision w - 1)) clear
    simp [small,bit] at zero

theorem quiet (x : Value w) (hn : nan x = true) :
    canonical w (Ieee.quiet (format w) x) = (nanWord w).toBitVec := by
  have high : exponent x = top w := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hn).1
  rw [canonical,isNan,quiet_nan _ high,ite_eq_left rfl]

theorem canonical_default (w : Bool) :
    canonical w (Ieee.defaultNan (format w)) = (nanWord w).toBitVec := by
  cases w <;> decide +kernel

def number (w : Bool) (result : ExactResult) : Bits 64 :=
  canonical w (Ieee.finish (format w) Mxcsr.initial [] result).value

theorem finish (w : Bool) (result : ExactResult) (ex : List FloatException) :
    canonical w (Ieee.finish (format w) Mxcsr.initial ex result).value = number w result := by
  cases result <;> rfl

theorem numeric (w : Bool) (xs : List (Value w)) (result : ExactResult) :
    canonical w (Ieee.operate (format w) Mxcsr.initial xs result).value =
      if xs.any nan then (nanWord w).toBitVec else number w result := by
  have pred : (fun x => Ieee.isNan (Ieee.unpack (format w) Mxcsr.initial x)) =
      (fun x : Value w => nan x) := funext isNan
  unfold Ieee.operate
  rw [pred]
  cases h : xs.find? nan with
  | none =>
    have eq := List.find?_eq_none.mp h
    rw [show xs.any nan = false by simpa [List.any_eq_false] using eq]
    exact finish w _ _
  | some x =>
    have flag : nan x = true := List.find?_some h
    have found : xs.any nan = true :=
      List.any_eq_true.mpr ⟨x,List.mem_of_find?_eq_some h,flag⟩
    rw [found]
    exact quiet x flag

#print axioms numeric

end LeanExe.X86.Execution.SSE
