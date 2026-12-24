module

public import Demos.ATC.SampleAge

@[expose] public section

namespace Demos.ATC.Footprint

/-- A position has the elapsed time of a possible measurement whose
receipt precedes the decision or coincides with it. -/
def AtTime (b : Bounds) (c : Clock) (p : Position) : Prop :=
  Possible b p ∧ ∃ m r, Timed c m r ∧ r ≤ c.now.toNat ∧ p.age = ↑(c.now.toNat - m)

theorem timed_extremes {b : Bounds} {c : Clock} (ready : clock c = (1, b.age))
    (ordered : b.Ordered) : AtTime b c (worst b) ∧ AtTime b c (best b) := by
  have h := clock_exact c
  rw [ready] at h
  have ⟨valid, all⟩ := h.2.2.2.1.mp rfl
  have eq := (h.2.2.2.2.2 rfl).1
  have ok := (timed_iff c).mp valid
  have t : Timed c c.mLo.toNat c.rHi.toNat := by
    simp only [Clock.Ordered, UInt64.le_iff_toNat_le, Timed] at *
    exact ⟨Nat.le_refl _, ok.1, ok.2.1, Nat.le_refl _, ok.2.2⟩
  have age : (b.age.toNat : Rat) = ↑(c.now.toNat - c.mLo.toNat) := by rw [eq]
  obtain ⟨x, y⟩ := extremes ordered
  exact ⟨⟨x, _, _, t, (all _ _ t).1, age⟩, ⟨y, _, _, t, (all _ _ t).1, age⟩⟩

def Result (b : Bounds) (allowed : Position → Prop) (v : UInt64) : Prop :=
  (v = 0 ↔ ¬b.Fits) ∧
  (v = 5 ↔ b.Fits ∧ ¬∃ p, allowed p) ∧
  (v = 1 ↔ b.Fits ∧ (∃ p, allowed p) ∧ ∀ p, allowed p → p.Beyond) ∧
  (v = 2 ↔ b.Fits ∧ (∃ p, allowed p) ∧ ∀ p, allowed p → ¬p.Beyond) ∧
  (v = 4 ↔ b.Fits ∧ (∃ p, allowed p ∧ p.Beyond) ∧ ∃ p, allowed p ∧ ¬p.Beyond)

theorem timed_iff_beyond (b : Bounds) (c : Clock) (ready : clock c = (1, b.age)) :
    Result b (AtTime b c) (assess b) := by
  have h : Result b (Possible b) (assess b) := assess_iff b
  have realized : (∃ p, Possible b p) ↔ ∃ p, AtTime b c p :=
    ⟨fun t => ⟨_, (timed_extremes ready ((inhabited_iff b).mp t)).1⟩,
      fun ⟨p, hp⟩ => ⟨p, hp.1⟩⟩
  have beyond : (∃ p, Possible b p ∧ p.Beyond) ↔ ∃ p, AtTime b c p ∧ p.Beyond := by
    constructor
    · rintro ⟨p, hp, yes⟩
      have ok := (inhabited_iff b).mp ⟨_,hp⟩
      exact ⟨_, (timed_extremes ready ok).2, (between hp).2 yes⟩
    · exact fun ⟨p, hp, yes⟩ => ⟨p, hp.1, yes⟩
  have short : (∃ p, Possible b p ∧ ¬p.Beyond) ↔ ∃ p, AtTime b c p ∧ ¬p.Beyond := by
    constructor
    · rintro ⟨p, hp, no⟩
      have ok := (inhabited_iff b).mp ⟨_,hp⟩
      exact ⟨_, (timed_extremes ready ok).1, mt (between hp).1 no⟩
    · exact fun ⟨p, hp, no⟩ => ⟨p, hp.1, no⟩
  have every (a : Position → Prop) : (∀ p, a p → p.Beyond) ↔ ¬∃ p, a p ∧ ¬p.Beyond := by
    simp
  have none (a : Position → Prop) : (∀ p, a p → ¬p.Beyond) ↔ ¬∃ p, a p ∧ p.Beyond := by
    simp
  unfold Result at *
  simp only [every, none, realized, beyond, short] at h ⊢
  exact h

end Demos.ATC.Footprint
