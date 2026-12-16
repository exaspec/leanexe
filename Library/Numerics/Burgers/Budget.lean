module

public import Library.Numerics.Burgers.Program

@[expose] public section

namespace Library.Numerics.Burgers

/-- Only bounded dimensions reach the cost arithmetic or the coefficient scans. -/
def budgetDimensions (K n nx nt : UInt64) : Bool :=
  1 ≤ K && K ≤ 4096 && 1 ≤ n && n ≤ 4096 && 1 ≤ nx && nx ≤ 65536 && 1 ≤ nt && nt ≤ 65536

/-- The published reservation allows 11 full row pairs, 6 first time derivatives and
1 second time derivative per mode and cell.  Sharing `v_x` leaves one full pair unused. -/
def budgetRows (n : UInt64) : UInt64 :=
  if n ≤ 1 then 22 * n else 22 * n + 12 * (n - 1) + 2 * (n - 2)

/-- Charge one unit per reserved coefficient access. Validate two arrays of size 2Kn and
one of size 2K, read four initial coefficients per mode, then reserve two derivative rows
per mode for each series.  Each cell evaluates 5 series at its center, 5 more for `r_x`,
6 more for `r_t`, and one `v_x` shared by both derivatives and the slope.
This meters coefficient work only. It excludes argument marshalling and fixed-cost operations. -/
def budgetCost (K n nx nt : UInt64) : UInt64 :=
  4 * (K * n) + 6 * K + budgetRows n * K * (nx * nt)

/-- A refused request returns status 4 before inspecting the arrays. Bad dimensions have
priority over the budget. All other validation and all certificates use the original checker. -/
def burgersCheckBudgetWith (inv half etab : Array UInt64) (nu len horizon tol : Float)
    (K n nx nt budget : UInt64)
    (v f u0 : Array Float) : Result :=
  if budgetDimensions K n nx nt then
    if budgetCost K n nx nt ≤ budget then
      burgersCheckWith inv half etab nu len horizon tol K n nx nt v f u0
    else ⟨4, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

/-- The budgeted checker using the same embedded tables as `burgersCheck`. -/
def burgersCheckBudget (nu len horizon tol : Float) (K n nx nt budget : UInt64)
    (v f u0 : Array Float) : Result :=
  burgersCheckBudgetWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
    Library.Numerics.Float64.Exp.expTable nu len horizon tol K n nx nt budget v f u0

def reserved (K n nx nt : Nat) : Nat :=
  4 * (K * n) + 6 * K + (22 * n + 12 * (n - 1) + 2 * (n - 2)) * K * (nx * nt)

theorem budgetRows_exact {n : UInt64} (hn : n.toNat ≤ 4096) :
    (budgetRows n).toNat = 22 * n.toNat + 12 * (n.toNat - 1) + 2 * (n.toNat - 2) := by
  unfold budgetRows
  split <;> rename_i h <;> simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h
  · simp only [UInt64.toNat_mul, UInt64.reduceToNat]
    omega
  · rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul,
      UInt64.toNat_mul, UInt64.toNat_sub_of_le _ 1 (by simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega),
      UInt64.toNat_sub_of_le _ 2 (by simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat, Nat.mod_add_mod, Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt (by omega)

/-- The charged sum fits in one word, even at 4096 modes, 4096 terms and a 65536² grid. -/
theorem budgetCost_exact {K n nx nt : UInt64} (h : budgetDimensions K n nx nt = true) :
    (budgetCost K n nx nt).toNat = reserved K.toNat n.toNat nx.toNat nt.toNat := by
  simp only [budgetDimensions, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.reduceToNat] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hk⟩, _⟩, hn⟩, _⟩, hx⟩, _⟩, ht⟩ := h
  have rows := Nat.mul_le_mul hk hn
  have cells := Nat.mul_le_mul hx ht
  have coeff : 22 * n.toNat + 12 * (n.toNat - 1) + 2 * (n.toNat - 2) ≤ 36 * 4096 := by omega
  have grid := Nat.mul_le_mul (Nat.mul_le_mul coeff hk) cells
  simp only [budgetCost, reserved, budgetRows_exact hn, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat,
    Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- Count shorter derivative rows separately. Each time derivative drops one coefficient
until the row is empty.  All 17 series in every cell fit the reservation. -/
theorem coefficient_bound (K n nx nt : Nat) :
    (4 * (K * n) + 2 * K) + 4 * K +
      ((4 * n + (n - 1)) + (4 * n + (n - 1)) +
        (n + 4 * (n - 1) + (n - 2)) + n) * 2 * K * (nx * nt) ≤ reserved K n nx nt := by
  unfold reserved
  exact Nat.add_le_add (by omega)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

theorem budget_decision (nu len horizon tol : Float) (K n nx nt budget : UInt64)
    (v f u0 : Array Float) (h : budgetDimensions K n nx nt = true) :
    burgersCheckBudget nu len horizon tol K n nx nt budget v f u0 =
      if reserved K.toNat n.toNat nx.toNat nt.toNat ≤ budget.toNat then
        burgersCheck nu len horizon tol K n nx nt v f u0
      else ⟨4, 0.0, 0.0, 0.0, 0.0⟩ := by
  simp only [burgersCheckBudget, burgersCheckBudgetWith, burgersCheck, h, ite_true, UInt64.le_iff_toNat_le, budgetCost_exact h]

/-- After a failed slab, skipping every remaining step leaves the entire result unchanged. -/
theorem failed_suffix (inv half etab : Array UInt64) (nu len : Float) (K n nx : UInt64)
    (v f : Array Float) (W sq D : Interval.Interval) (Q R G : Float)
    (times : UInt64 → Interval.Interval) (count : UInt64) :
    LeanExe.loop count (false, Q, R, G) (fun j s =>
      slabStep inv half etab nu len K n nx v f W sq D (times j) s) = (false, Q, R, G) := by
  unfold LeanExe.loop
  induction count.toNat with
  | zero => rw [Nat.fold_zero]
  | succ m ih => rw [Nat.fold_succ, ih]; rfl

#print axioms budgetRows_exact
#print axioms budgetCost_exact
#print axioms coefficient_bound
#print axioms budget_decision
#print axioms failed_suffix

end Library.Numerics.Burgers
