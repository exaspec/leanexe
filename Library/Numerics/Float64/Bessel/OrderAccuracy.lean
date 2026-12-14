module

public import Library.Numerics.Float64.Bessel.OrderBounds
public import Library.Numerics.Float64.Bessel.Scaled

@[expose] public section

/-!
An a posteriori accuracy check for a binary64 answer, using only rationals in
the decision. The real reference is the power series or recurrence of BesselOrderN.
The relative error uses the magnitude of the function itself. The error bound
therefore also holds with the larger modulus √(J² + Y²).
-/

namespace Library.Numerics.Float64.Bessel.OrderAccuracy

open LeanExe.ProofKit LeanExe.ProofKit.PolyBound BesselOrderN OrderBounds CodeLib.IEEE64

def Accurate (answer : Float) (v : ℝ) (k : ℕ) : Prop :=
  answer.isFinite = true ∧ |value answer.toBits - v| ≤ (k : ℝ) / 2 ^ 53 * |v|

def accepts (b : Ball) (w : UInt64) (k : ℕ) : Bool :=
  decide (qabs (b.mid - ratOfWord w) + b.rad ≤ (k : ℚ) / 2 ^ 53 * (qabs b.mid - b.rad))

theorem sound {b : Ball} {v : ℝ} {k : ℕ} {answer : Float}
    (h : Covers b v) (hf : answer.isFinite = true) (ha : accepts b answer.toBits k = true) :
    Accurate answer v k := by
  unfold accepts at ha
  have he := BesselConstants.Encl.recenter h (of_decide_eq_true ha)
  unfold BesselConstants.Encl at he
  push_cast [qabs_cast, ratOfWord_cast] at he
  have hl : |(b.mid : ℝ)| - b.rad ≤ |v| := by
    unfold Covers BesselConstants.Encl at h
    rw [abs_sub_comm] at h
    linarith [abs_sub_abs_le_abs_sub (b.mid : ℝ) v]
  refine ⟨hf, ?_⟩
  rw [abs_sub_comm]
  exact he.trans (mul_le_mul_of_nonneg_left hl (by positivity))

theorem opposite {a b : Float} {v : ℝ} {k : ℕ} (h : Accurate a v k)
    (hf : b.isFinite = true) (hb : ratOfWord b.toBits = -ratOfWord a.toBits) :
    Accurate b (-v) k := by
  have hw : value b.toBits = -value a.toBits := by
    rw [← ratOfWord_cast, ← ratOfWord_cast, hb, Rat.cast_neg]
  refine ⟨hf, ?_⟩
  rw [hw, neg_sub_neg, abs_sub_comm, abs_neg]
  exact h.2

/-- A certificate for the second kind at a binary64 input, for any natural order. -/
theorem yn_certificate (x : UInt64) (n s l m k : ℕ) (answer : Float)
    (hx : 0 < ratOfWord x) (hz : qabs (ratOfWord x ^ 2 / 4) ≤ 25) (hn : 10 ≤ n)
    (ht : qabs (offset (ratOfWord x) s) < 1) (hf : answer.isFinite = true)
    (ha : accepts (advance (ratOfWord x) (ySeed (ratOfWord x) n s l) m).1 answer.toBits k = true) :
    Accurate answer (Yn (value x) m) k := by
  rw [← ratOfWord_cast]
  exact sound (yn_ok _ n s l m hx hz hn ht) hf ha

#print axioms sound
#print axioms opposite
#print axioms yn_certificate

end Library.Numerics.Float64.Bessel.OrderAccuracy
