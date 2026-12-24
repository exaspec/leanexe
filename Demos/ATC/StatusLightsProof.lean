module

public import Demos.ATC.StatusLights

@[expose] public section

namespace Demos.ATC.StatusLights

theorem current_exact (previous change : UInt64) :
    Assessment.Reply (previous ≤ 1 ∧ change ≤ 2)
      (Current (previous = 1) change.toNat)
      (current previous change) := by
  unfold current Current
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem scan_exact (partialView visual asde : UInt64) :
    Assessment.Reply (partialView ≤ 1 ∧ visual ≤ 1 ∧ asde ≤ 1)
      (Scan (partialView = 1) (visual = 1) (asde = 1))
      (scan partialView visual asde) := by
  unfold scan Scan
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem shutdown_exact (reported examined empty illuminated : UInt64) :
    Assessment.Reply (reported ≤ 1 ∧ examined ≤ 1 ∧ empty ≤ 1 ∧ illuminated ≤ 1)
      (Shutdown (reported = 1) (examined = 1) (empty = 1) (illuminated = 1))
      (shutdown reported examined empty illuminated) := by
  unfold shutdown Shutdown
  apply Assessment.evaluate
  intro hv
  rfl

theorem reissue_exact (required observedOff stillClear applicable : UInt64) :
    Assessment.Reply (required ≤ 1 ∧ observedOff ≤ 1 ∧ stillClear ≤ 1 ∧ applicable ≤ 1)
      (Reissue (required = 1) (observedOff = 1) (stillClear = 1) (applicable = 1))
      (reissue required observedOff stillClear applicable) := by
  unfold reissue Reissue
  apply Assessment.evaluate
  intro hv
  rfl

theorem operational_exact (powered trustworthy released : UInt64) :
    Assessment.Reply (powered ≤ 1 ∧ trustworthy ≤ 1 ∧ released ≤ 1)
      (Operational (powered = 1) (trustworthy = 1) (released = 1))
      (operational powered trustworthy released) := by
  unfold operational Operational
  apply Assessment.evaluate
  intro hv
  rfl

theorem requested_exact (request adjusted : UInt64) :
    Assessment.Reply (request ≤ 1 ∧ adjusted ≤ 1)
      (Requested (request = 1) (adjusted = 1))
      (requested request adjusted) := by
  unfold requested Requested
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem confirmed_cons (u : Update) (h : List Update) :
    Confirmed (u :: h) ↔ u = .confirm ∨ (u = .other ∧ Confirmed h) := by
  constructor
  · rintro ⟨_ | ⟨x, xs⟩, older, eq, next⟩
    · exact Or.inl (List.cons.inj eq).1
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact Or.inr ⟨next _ (by simp), xs, older, rfl, fun z hz => next z (by simp [hz])⟩
  · rintro (rfl | ⟨rfl, newer, older, rfl, hn⟩)
    · exact ⟨[], h, rfl, by simp⟩
    · refine ⟨.other :: newer, older, rfl, ?_⟩
      simpa using hn

def run : List Update → UInt64
  | [] => 2
  | u :: h => current (if run h = 1 then 1 else 0) u.code

theorem history_exact (h : List Update) : run h = 1 ↔ Confirmed h := by
  induction h with
  | nil => simp [run, Confirmed]
  | cons u h ih =>
    rw [confirmed_cons, ← ih]
    cases u <;> by_cases eq : run h = 1 <;> simp [run, current, Update.code, eq]

theorem both_current (communication shutdownRecord : List Update) (powered : UInt64)
    (hp : powered ≤ 1) :
    operational powered (if run communication = 1 then 1 else 0)
        (if run shutdownRecord = 1 then 1 else 0) = 1 ↔
      powered = 1 ∧ Confirmed communication ∧ Confirmed shutdownRecord := by
  rw [← history_exact, ← history_exact]
  by_cases hc : run communication = 1 <;> by_cases hs : run shutdownRecord = 1 <;>
    simp [operational, hp, hc, hs]

end Demos.ATC.StatusLights
