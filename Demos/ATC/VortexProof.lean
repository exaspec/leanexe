module

public import Demos.ATC.Vortex

@[expose] public section

namespace Demos.ATC.Vortex

open Words

def Answer (valid criterion : Prop) (r : UInt64) : Prop :=
  (r = 0 ↔ ¬valid) ∧ (r = 1 ↔ valid ∧ criterion) ∧ (r = 2 ↔ valid ∧ ¬criterion)

theorem index_cases {p : UInt64} (lo : 1 ≤ p) (hi : p ≤ 13) :
    p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 := by
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at lo hi ⊢
  simp at lo hi ⊢
  omega

theorem geometry_exact (p gap offset cross : UInt64) :
    Answer (1 ≤ p ∧ p ≤ 13 ∧ cross ≤ 1)
      (Applies p.toNat gap.toNat offset.toNat (cross = 1))
      (geometry p gap offset cross) := by
  unfold geometry
  split
  next hv =>
    rcases index_cases hv.1 hv.2.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Answer, hv, Applies, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
        ← UInt64.toNat_inj] <;> (repeat' split) <;> simp_all <;> omega
  next hv => simp [Answer, hv]

theorem elapsed_exact (s₀ s₁ t₀ t₁ d : UInt64) :
    Timing s₀ s₁ t₀ t₁ d (elapsed s₀ s₁ t₀ t₁ d) := by
  by_cases v : s₀ ≤ s₁ ∧ t₀ ≤ t₁
  · have early : World s₀ s₁ t₀ t₁ s₀.toNat t₁.toNat :=
      ⟨Rat.le_refl, Rat.natCast_le_natCast.mpr (UInt64.le_iff_toNat_le.mp v.1),
        Rat.natCast_le_natCast.mpr (UInt64.le_iff_toNat_le.mp v.2), Rat.le_refl⟩
    have late : World s₀ s₁ t₀ t₁ s₁.toNat t₀.toNat :=
      ⟨early.2.1, Rat.le_refl, Rat.le_refl, early.2.2.1⟩
    have present : ∃ s t, World s₀ s₁ t₀ t₁ s t := ⟨_, _, early⟩
    have good : (∀ s t, World s₀ s₁ t₀ t₁ s t → s + d.toNat ≤ t) ↔
        s₁.toNat + d.toNat ≤ t₀.toNat := by
      simpa [World, and_imp] using separated_iff v.1 v.2 d.toNat
    have bad : (∀ s t, World s₀ s₁ t₀ t₁ s t → t < s + d.toNat) ↔
        t₁.toNat < s₀.toNat + d.toNat := by
      constructor
      · intro h
        have e := h _ _ early
        rwa [← Rat.natCast_add, Rat.natCast_lt_natCast] at e
      · intro h s t hw
        have e := Rat.natCast_lt_natCast.mpr h
        rw [Rat.natCast_add] at e
        unfold World at hw
        grind
    have meets : (∃ s t, World s₀ s₁ t₀ t₁ s t ∧ s + d.toNat ≤ t) ↔
        s₀.toNat + d.toNat ≤ t₁.toNat := by
      rw [← Nat.not_lt, ← bad]
      simp [Rat.not_lt]
    have misses : (∃ s t, World s₀ s₁ t₀ t₁ s t ∧ t < s + d.toNat) ↔
        t₀.toNat < s₁.toNat + d.toNat := by
      rw [← Nat.not_le, ← good]
      simp [Rat.not_le]
    have diff (x y : UInt64) : (x ≤ y ∧ d ≤ y - x) ↔ x.toNat + d.toNat ≤ y.toNat := by
      by_cases h : x ≤ y
      · rw [UInt64.le_iff_toNat_le (a := d), UInt64.toNat_sub_of_le _ _ h]
        rw [UInt64.le_iff_toNat_le] at h ⊢
        omega
      · simp only [UInt64.le_iff_toNat_le] at h ⊢
        omega
    simp only [Timing, present, good, bad, meets, misses, elapsed, diff]
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at v ⊢
    repeat' first | split | simp | omega
  · have empty (s t : Rat) : ¬World s₀ s₁ t₀ t₁ s t := by
      rintro ⟨a,b,c,e⟩
      exact v ⟨UInt64.le_iff_toNat_le.mpr (Rat.natCast_le_natCast.mp (Rat.le_trans a b)),
        UInt64.le_iff_toNat_le.mpr (Rat.natCast_le_natCast.mp (Rat.le_trans c e))⟩
    have h : s₁ < s₀ ∨ t₁ < t₀ := by
      simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at v ⊢
      omega
    simp [Timing, elapsed, h, empty]

def ValidException (p choice lead following pilot suggested army sameDirection
    successive visual reducing : UInt64) : Prop :=
  1 ≤ p ∧ p ≤ 13 ∧ 1 ≤ choice ∧ choice ≤ 3 ∧ lead ≤ 8 ∧ following ≤ 8 ∧
    pilot ≤ 1 ∧ suggested ≤ 1 ∧ army ≤ 1 ∧ sameDirection ≤ 1 ∧ successive ≤ 1 ∧
    visual ≤ 1 ∧ reducing ≤ 1

theorem class_iff {x : UInt64} (h : x ≤ 8) (c : WakeClass) :
    classOf x = c ↔ x = classWord c := by
  exact ⟨fun e => by rw [← e, classWord_classOf h], fun e => by rw [e, classOf_classWord]⟩

theorem exception_exact (p choice lead following distance pilot suggested army sameDirection
    successive visual reducing : UInt64) :
    Answer (ValidException p choice lead following pilot suggested army sameDirection
        successive visual reducing)
      (Exception p.toNat choice.toNat (classOf lead) (classOf following) distance.toNat
        (pilot = 1) (suggested = 1) (army = 1) (sameDirection = 1)
        (successive = 1) (visual = 1) (reducing = 1))
      (exception p choice lead following distance pilot suggested army sameDirection
        successive visual reducing) := by
  unfold exception ValidException
  split
  next hv =>
    have hl := hv.2.2.2.2.1
    have hf := hv.2.2.2.2.2.1
    have a : classWord .A = 0 := by decide
    simp only [Answer, Exception, ne_eq, class_iff hl, class_iff hf, a,
      UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
    simp at hv ⊢
    repeat' split
    all_goals simp <;> omega
  next hv => simp [Answer, hv]

theorem table_iff (l f : WakeClass) (n : Nat) :
    FAA.WakeInterval l f n ↔ (wakeSeconds l f).toNat ≠ 0 ∧ (wakeSeconds l f).toNat = n := by
  rw [← Wake.interval_iff, wakeSeconds_eq]
  cases h : Wake.interval l f with
  | none => simp
  | some m => simp [interval_nonzero h]

theorem raised (l f : WakeClass) (n : Nat) :
    (∃ k, FAA.WakeInterval l f k ∧ n = k + 60) ↔
      (wakeSeconds l f).toNat ≠ 0 ∧ n = (wakeSeconds l f).toNat + 60 := by
  simp only [table_iff, and_assoc]
  constructor
  · rintro ⟨k, h, rfl, e⟩
    exact ⟨h, e⟩
  · rintro ⟨h, e⟩
    exact ⟨_, h, rfl, e⟩

def Scheduled (p lead following r : UInt64) : Prop :=
  (r ≠ 0 ↔ 1 ≤ p ∧ p ≤ 13 ∧ lead ≤ 8 ∧ following ≤ 8) ∧
    (r ≠ 0 → ∀ n, Minimum p.toNat (classOf lead) (classOf following) n ↔
      1 < r ∧ r.toNat = n)

set_option maxHeartbeats 550000 in
theorem seconds_exact (p lead following : UInt64) :
    Scheduled p lead following (seconds p lead following) := by
  unfold seconds Scheduled
  split
  next hv =>
    have hl := hv.2.2.1
    have hf := hv.2.2.2
    have e : classWord .E = 4 := by decide
    have f : classWord .F = 5 := by decide
    have g : classWord .G = 6 := by decide
    have h : classWord .H = 7 := by decide
    have i : classWord .I = 8 := by decide
    have bounds (x y : WakeClass) : (wakeSeconds x y).toNat = 0 ∨
        (wakeSeconds x y).toNat = 120 ∨ (wakeSeconds x y).toNat = 180 := by
      cases x <;> cases y <;> decide +kernel
    have cat (x y : WakeClass) : x = .E →
        ((wakeSeconds x y).toNat ≠ 0 ↔ y = .I) := by
      rintro rfl
      cases y <;> decide +kernel
    have hc := cat (classOf lead) (classOf following)
    rw [class_iff hl, class_iff hf, e, i] at hc
    have b := bounds (classOf lead) (classOf following)
    simp only [Minimum, raised]
    simp only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, table_iff,
      class_iff hl, class_iff hf, e, f, g, h, i]
    generalize wakeSeconds (classOf lead) (classOf following) = w at hc b ⊢
    have plus : w.toNat + 60 < 18446744073709551616 := by omega
    simp only [← UInt64.toNat_inj] at hc
    simp at hc
    rcases index_cases hv.1 hv.2.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [hl, hf, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] <;>
      (repeat' split) <;> simp_all [← UInt64.toNat_inj, Nat.mod_eq_of_lt plus] <;>
      intros <;> omega
  next hv => simp [hv]

end Demos.ATC.Vortex
