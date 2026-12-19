module

public import LeanExe.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Library.Numerics.Filters.Kalman.Model

noncomputable section

/-- The state immediately after an observation. -/
structure Estimate where
  mean : ℝ
  variance : ℝ

def gain (p r : ℝ) := p / (p + r)

/-- Error variance for a linear correction of gain a, given uncorrelated
prediction and observation errors with variances p and r. -/
def risk (p r a : ℝ) := (1 - a) ^ 2 * p + a ^ 2 * r

def correct (p r : ℝ) := gain p r * r

/-- Random walk with process variance q per sample. -/
def step (q r : ℝ) (s : Estimate) (z : ℝ) : Estimate :=
  let p := s.variance + q
  ⟨s.mean + gain p r * (z - s.mean), correct p r⟩

def run (q r : ℝ) (s : Estimate) (zs : List ℝ) := zs.foldl (step q r) s

theorem gain_bounds {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    0 ≤ gain p r ∧ gain p r < 1 :=
  ⟨div_nonneg hp (by positivity), (div_lt_one (by positivity : 0 < p + r)).mpr (by linarith)⟩

theorem variance_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    0 ≤ correct p r := mul_nonneg (gain_bounds hp hr).1 hr.le

theorem variance_decreases {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    correct p r ≤ p := by
  unfold correct gain
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < p + r)]
  nlinarith [sq_nonneg p]

theorem variance_monotone {p t r : ℝ} (hp : 0 ≤ p) (ht : p ≤ t) (hr : 0 < r) :
    correct p r ≤ correct t r := by
  have h := hp.trans ht
  apply mul_le_mul_of_nonneg_right _ hr.le
  unfold gain
  rw [div_le_div_iff₀ (by positivity : 0 < p + r) (by positivity : 0 < t + r)]
  nlinarith [mul_le_mul_of_nonneg_right ht hr.le]

theorem risk_gap {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (a : ℝ) :
    risk p r a = correct p r + (p + r) * (a - gain p r) ^ 2 := by
  have h : 0 < p + r := by positivity
  unfold risk correct gain
  field_simp
  ring

theorem gain_optimal {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (a : ℝ) :
    risk p r (gain p r) ≤ risk p r a := by
  rw [risk_gap hp hr, risk_gap hp hr a, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero]
  exact le_add_of_nonneg_right (by positivity)

theorem weighted {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (x z : ℝ) :
    r / (p + r) * x + gain p r * z = x + gain p r * (z - x) := by
  have h : 0 < p + r := by positivity
  unfold gain
  field_simp
  ring

theorem run_variance {s : Estimate} {q r : ℝ} (hs : 0 ≤ s.variance)
    (hq : 0 ≤ q) (hr : 0 < r) (zs : List ℝ) :
    0 ≤ (run q r s zs).variance := by
  induction zs generalizing s with
  | nil => exact hs
  | cons z zs ih => exact ih (s := step q r s z) (variance_nonneg (add_nonneg hs hq) hr)

end

#print axioms gain_optimal
#print axioms variance_decreases
#print axioms run_variance
end Library.Numerics.Filters.Kalman.Model
