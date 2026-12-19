module

public import Library.Numerics.Filters.Kalman.Proof
public import Library.Numerics.Interval.ArithEncloses

@[expose] public section

namespace Library.Numerics.Filters.Kalman
open Library.Numerics.Interval

noncomputable def realOf (x : Float) : ℝ := CodeLib.IEEE64.value x.toBits

theorem binary64_laws : Laws realOf Encloses where
  pt _ h := (point_sound h).2
  plus := encloses_add
  prod := encloses_mul
  quot := encloses_div
  clip ha hx h := by
    obtain ⟨ok, hc⟩ := clamp_sound h
    exact hc _ (ha ok) (zero_lit_value.2.trans_le hx) (ha ok).2.2.2.2

theorem run_contains (x p q r : Float) (zs : Array Float)
    (hp : 0 ≤ realOf p) (hq : 0 ≤ realOf q) (hr : 0 < realOf r)
    (ok : (run x p q r zs).status = 0) :
    let m := Model.run (realOf q) (realOf r) ⟨realOf x, realOf p⟩ (zs.toList.map realOf)
    Contains (run x p q r zs).mean m.mean ∧
      Contains (run x p q r zs).variance m.variance ∧ 0 ≤ m.variance := by
  obtain ⟨a, b, c, d, e⟩ := run_sound binary64_laws x p q r zs hp hq hr ok
  exact ⟨c a, d b, e⟩

#print axioms run_contains
/-- The start check establishes the sign of the actual binary64 prior. -/
theorem start_rep (x p : Float) :
    Rep Encloses (start x p) ⟨realOf x, realOf p⟩ := by
  unfold start Rep
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := (le_iff_value zero_lit_value.1 ((finite_iff p).mp (decide_eq_true h.1.2))).mp h.2
    rw [zero_lit_value.2] at hp
    exact fun _ => ⟨by simp [point, h.1.1], by simp [point, h.1.2],
      binary64_laws.pt _, binary64_laws.pt _, hp⟩
  · simp

/-- A rejected state is sticky. An accepted update itself supplies the
sign hypotheses used by the arithmetic proof. -/
theorem step_rep {s : State} {m : Model.Estimate} (hs : Rep Encloses s m)
    (q r z : Float) :
    Rep Encloses (step s q r z) (Model.step (realOf q) (realOf r) m (realOf z)) := by
  intro ok
  have accepted := ok
  unfold step at accepted
  split at accepted
  · split at accepted
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨fq, q0⟩, fr⟩, r0⟩, _⟩ := h
      have hq := (le_iff_value zero_lit_value.1 ((finite_iff q).mp (decide_eq_true fq))).mp q0
      have hr := (lt_iff_value zero_lit_value.1 ((finite_iff r).mp (decide_eq_true fr))).mp r0
      rw [zero_lit_value.2] at hq hr
      exact step_sound binary64_laws hs hq hr z ok
    · simp at accepted
  · rename_i failed
    exact False.elim (failed (beq_iff_eq.mpr accepted))

/-- Status zero suffices, including the empty trace where q and r are
never consumed. -/
theorem accepted_contains (x p q r : Float) (zs : Array Float)
    (ok : (run x p q r zs).status = 0) :
    let m := Model.run (realOf q) (realOf r) ⟨realOf x, realOf p⟩ (zs.toList.map realOf)
    Contains (run x p q r zs).mean m.mean ∧
      Contains (run x p q r zs).variance m.variance ∧ 0 ≤ m.variance := by
  have fold : ∀ (ls : List Float) (s : State) (m : Model.Estimate), Rep Encloses s m →
      Rep Encloses (ls.foldl (fun a z => step a q r z) s)
        ((ls.map realOf).foldl (Model.step (realOf q) (realOf r)) m) := by
    intro ls
    induction ls with
    | nil => exact fun _ _ hs => hs
    | cons z zs ih => exact fun _ _ hs => ih _ _ (step_rep hs q r z)
  unfold run at ok ⊢
  rw [← Array.foldl_toList] at ok ⊢
  obtain ⟨a, b, c, d, e⟩ := fold zs.toList _ _ (start_rep x p) ok
  exact ⟨c a, d b, e⟩

#print axioms accepted_contains
end Library.Numerics.Filters.Kalman
