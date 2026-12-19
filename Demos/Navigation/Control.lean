module

public import Demos.Navigation.Program

@[expose] public section
namespace Demos.Navigation
open Library.Numerics.Interval

/-- The decision of the executable is consistent with the interval it
reports. A rejection commits exactly the same pair of matrices as a coast.
This property does not assume the numerical interval is accurate. -/
def Decision (s coast : Track) (g : Float) : Prop :=
  s.status = 0 →
    (s.verdict = 1 ∧ s.distance.hi ≤ g) ∨
    (s.verdict = 2 ∧ g < s.distance.lo ∧ coast.status = 0 ∧
      s.lower = coast.lower ∧ s.upper = coast.upper)

private theorem finish_accept (old : Track) (l u : Array Interval) (d : Interval)
    (g : Float) (hc : d.hi ≤ g) (coast : Track) :
    Decision (finish old l u 1 d) coast g := by
  unfold Decision finish
  dsimp only
  split
  · exact fun _ => Or.inl ⟨rfl, hc⟩
  · simp

private theorem finish_reject (old : Track) (l u : Array Interval) (d : Interval)
    (g : Float) (hc : g < d.lo) :
    Decision (finish old l u 2 d) (finish old l u 0 (point 0.0)) g := by
  unfold Decision finish
  dsimp only
  split
  · exact fun _ => Or.inr ⟨rfl, hc, rfl, rfl, rfl⟩
  · simp

theorem observe_decision (old : Track) (l u : Array Interval) (r z : Array Float) (g : Float) :
    Decision (observe old l u r z g) (finish old l u 0 (point 0.0)) g := by
  unfold observe
  dsimp only
  split
  · split
    · split
      · apply finish_accept
        assumption
      · split
        · apply finish_reject
          assumption
        · simp [Decision]
    · simp [Decision]
  · simp [Decision]

/-- A threshold crossing, malformed input or numerical failure never
advances either endpoint. This includes a failure already in the state. -/
def Unchanged (old s : Track) : Prop :=
  s.status ≠ 0 → s.lower = old.lower ∧ s.upper = old.upper

theorem finish_failure (old : Track) (l u : Array Interval) (v : UInt64) (d : Interval) :
    Unchanged old (finish old l u v d) := by
  unfold finish
  dsimp only
  split <;> simp [Unchanged]

theorem observe_failure (old : Track) (l u : Array Interval) (r z : Array Float) (g : Float) :
    Unchanged old (observe old l u r z g) := by
  unfold observe
  dsimp only
  split
  · split
    · split
      · apply finish_failure
      · split
        · apply finish_failure
        · simp [Unchanged]
    · simp [Unchanged]
  · simp [Unchanged]

theorem advance_failure (s : Track) (f : Array Interval) (q : Float)
    (kick r z : Array Float) (g : Float) : Unchanged s (advance s f q kick r z g) := by
  unfold advance
  dsimp only
  split
  · split
    · split
      · split
        · apply finish_failure
        · apply observe_failure
      · simp [Unchanged]
    · simp [Unchanged]
  · simp [Unchanged]

theorem navigate_failure (s : Track) (n dt q : Float) (kick r z : Array Float) (g : Float) :
    Unchanged s (navigate s n dt q kick r z g) := by
  unfold navigate navigateWith
  split
  · apply advance_failure
  · simp [Unchanged]

/-- With a measurement, the two successful outcomes are exclusive.
For an outlier the state agrees with a call with the fix removed. -/
theorem advance_decision (s : Track) (f : Array Interval) (q : Float)
    (kick r z : Array Float) (g : Float) (hz : z.size.toUInt64 ≠ 0) :
    Decision (advance s f q kick r z g) (advance s f q kick r #[] g) g := by
  unfold advance
  have empty : ((#[] : Array Float).size.toUInt64 == 0) = true := by decide
  have nonempty : (z.size.toUInt64 == 0) = false := by simp [hz]
  simp only [empty, nonempty, Bool.true_or, Bool.false_or, Bool.and_true, ite_true,
    Bool.false_eq_true, ite_false]
  split
  · split
    · rename_i ok
      rw [Bool.and_eq_true] at ok
      rw [ite_eq_left ok.1]
      split
      · exact observe_decision _ _ _ _ _ _
      · simp [Decision]
    · simp [Decision]
  · rename_i bad
    exact fun ok => False.elim (bad (beq_iff_eq.mpr ok))

theorem navigate_decision (s : Track) (n dt q : Float) (kick r z : Array Float) (g : Float)
    (hz : z.size.toUInt64 ≠ 0) :
    Decision (navigate s n dt q kick r z g) (navigate s n dt q kick r #[] g) g := by
  unfold navigate navigateWith
  split
  · exact advance_decision _ _ _ _ _ _ _ hz
  · simp [Decision]

#print axioms navigate_decision
#print axioms observe_decision
#print axioms navigate_failure
end Demos.Navigation
