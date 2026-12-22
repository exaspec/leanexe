module

public import Demos.ATC.RadarWake

@[expose] public section

/-! The checks against their statements: the cells against both tables on every pair, the
interval comparison against every rational distance between the bounds, and the exact condition of
every outcome of each assessment. -/

namespace Demos.ATC.RadarWake

open Demos.ATC (WakeClass)

/-! ## The tables -/

/-- A nonzero cell is the table's minimum, in milli-NM, for every table and pair. -/
theorem cell_minimum (t : Table) (l f : WakeClass) (m : Nat) :
    (tableCell t l f).toNat = m ∧ m ≠ 0 ↔ Minimum t l f m := by
  cases t <;> cases l <;> cases f <;>
    simp [tableCell, cell551, cell552, rowA, rowBD, rowC, rowI4, Minimum, Table551, Table552] <;>
    omega

/-- A zero cell is an empty cell of the table. -/
theorem cell_blank (t : Table) (l f : WakeClass) : tableCell t l f = 0 ↔ Blank t l f := by
  constructor
  · intro z m k
    have := (cell_minimum t l f m).mpr k
    rw [z] at this
    simp at this
    omega
  · intro b
    by_cases z : tableCell t l f = 0
    · exact z
    · exfalso
      refine b (tableCell t l f).toNat ((cell_minimum t l f _).mp ⟨rfl, fun e => z ?_⟩)
      exact UInt64.toNat_inj.mp (by simpa using e)

/-- The relations are functions: a pair has at most one minimum in a table. -/
theorem minimum_unique {t : Table} {l f : WakeClass} {m n : Nat} (km : Minimum t l f m)
    (kn : Minimum t l f n) : m = n := by
  obtain ⟨e1, _⟩ := (cell_minimum t l f m).mpr km
  obtain ⟨e2, _⟩ := (cell_minimum t l f n).mpr kn
  rw [← e1, ← e2]

/-- The on-approach table never requires less than Table 5-5-1 at a nonblank cell of Table
5-5-1. -/
theorem approach_dominates {l f : WakeClass} {m : Nat} (k : Table551 l f m) :
    ∃ m', Table552 l f m' ∧ m ≤ m' := by
  cases l <;> cases f <;> simp [Table551, Table552] at k ⊢ <;> omega

/-- Table 5-5-2 changes the cells (B, I), (C, I), (D, H), and (D, I) to 6 NM, adds (F, I) at
4 NM, and keeps every other cell of Table 5-5-1, an empty cell included. -/
theorem approach_changes (l f : WakeClass) (m : Nat) :
    Table552 l f m ↔
      ((l = .B ∧ f = .I ∨ l = .C ∧ f = .I ∨ l = .D ∧ f = .H ∨ l = .D ∧ f = .I) ∧ m = 6000) ∨
        (l = .F ∧ f = .I ∧ m = 4000) ∨ (¬ Changed l f ∧ Table551 l f m) := by
  cases l <;> cases f <;> simp [Table551, Table552, Changed]

/-! ## Distances -/

theorem cast_le (a b : UInt64) : ((a.toNat : Rat) ≤ (b.toNat : Rat)) ↔ a ≤ b := by
  rw [Rat.natCast_le_natCast, UInt64.le_iff_toNat_le]

theorem cast_lt (a b : UInt64) : ((a.toNat : Rat) < (b.toNat : Rat)) ↔ a < b := by
  rw [Rat.natCast_lt_natCast, UInt64.lt_iff_toNat_lt]

theorem within_lo {lo hi : UInt64} (h : lo ≤ hi) : Within lo hi (lo.toNat : Rat) :=
  ⟨Rat.le_refl, (cast_le lo hi).mpr h⟩

theorem within_hi {lo hi : UInt64} (h : lo ≤ hi) : Within lo hi (hi.toNat : Rat) :=
  ⟨(cast_le lo hi).mpr h, Rat.le_refl⟩

/-- Reversed bounds hold no distance. -/
theorem reversed_empty (lo hi : UInt64) : hi < lo ↔ ∀ d, ¬ Within lo hi d := by
  constructor
  · rintro h d ⟨a, b⟩
    have := (cast_lt hi lo).mpr h
    exact absurd (Rat.le_trans a b) (Rat.not_le.mpr this)
  · intro n
    by_cases h : hi < lo
    · exact h
    · exact absurd (within_lo (UInt64.not_lt.mp h)) (n _)

theorem compare_meets (r lo hi : UInt64) :
    compareBounds r .yes lo hi = .meets ↔ AllMeet r.toNat lo hi := by
  unfold compareBounds AllMeet
  by_cases h1 : hi < lo
  · simp only [h1, ite_true]
    constructor
    · intro e; cases e
    · rintro ⟨h, _⟩; exact absurd h1 (UInt64.not_lt.mpr h)
  · have lh := UInt64.not_lt.mp h1
    simp only [h1, ite_false]
    by_cases h2 : r ≤ lo
    · simp only [h2, ite_true, true_iff]
      refine ⟨lh, fun d ⟨a, _⟩ => Rat.le_trans ((cast_le r lo).mpr h2) a⟩
    · simp only [h2, ite_false]
      constructor
      · intro e; split at e <;> cases e
      · rintro ⟨_, all⟩
        exact absurd ((cast_le r lo).mp (all _ (within_lo lh))) h2

theorem compare_short (r lo hi : UInt64) :
    compareBounds r .yes lo hi = .short ↔ AllShort r.toNat lo hi := by
  unfold compareBounds AllShort
  by_cases h1 : hi < lo
  · simp only [h1, ite_true]
    constructor
    · intro e; cases e
    · rintro ⟨h, _⟩; exact absurd h1 (UInt64.not_lt.mpr h)
  · have lh := UInt64.not_lt.mp h1
    simp only [h1, ite_false]
    by_cases h2 : r ≤ lo
    · simp only [h2, ite_true]
      constructor
      · intro e; cases e
      · rintro ⟨_, all⟩
        exact absurd (all _ (within_lo lh)) (Rat.not_lt.mpr ((cast_le r lo).mpr h2))
    · simp only [h2, ite_false]
      by_cases h3 : hi < r
      · simp only [h3, ite_true, true_iff]
        exact ⟨lh, fun d ⟨_, b⟩ => by have := (cast_lt hi r).mpr h3; grind⟩
      · simp only [h3, ite_false]
        constructor
        · intro e; cases e
        · rintro ⟨_, all⟩
          exact absurd ((cast_lt hi r).mp (all _ (within_hi lh))) h3

theorem compare_straddle (r lo hi : UInt64) :
    compareBounds r .yes lo hi = .straddle ↔ Straddles r.toNat lo hi := by
  unfold compareBounds Straddles
  by_cases h1 : hi < lo
  · simp only [h1, ite_true]
    constructor
    · intro e; cases e
    · rintro ⟨⟨d, w, _⟩, _⟩; exact absurd w ((reversed_empty lo hi).mp h1 d)
  · have lh := UInt64.not_lt.mp h1
    simp only [h1, ite_false]
    by_cases h2 : r ≤ lo
    · simp only [h2, ite_true]
      constructor
      · intro e; cases e
      · rintro ⟨_, ⟨d, ⟨a, _⟩, s⟩⟩
        exact absurd (Rat.le_trans ((cast_le r lo).mpr h2) a) (Rat.not_le.mpr s)
    · simp only [h2, ite_false]
      by_cases h3 : hi < r
      · simp only [h3, ite_true]
        constructor
        · intro e; cases e
        · rintro ⟨⟨d, ⟨_, b⟩, s⟩, _⟩
          exact absurd (Rat.le_trans s b) (Rat.not_le.mpr ((cast_lt hi r).mpr h3))
      · simp only [h3, ite_false, true_iff]
        exact ⟨⟨_, within_hi lh, (cast_le r hi).mpr (UInt64.not_lt.mp h3)⟩,
          ⟨_, within_lo lh, (cast_lt lo r).mpr (UInt64.not_le.mp h2)⟩⟩

theorem compare_reversed (r lo hi : UInt64) :
    compareBounds r .yes lo hi = .inconsistent ↔ hi < lo := by
  unfold compareBounds
  by_cases h1 : hi < lo
  · simp [h1]
  · simp only [h1, ite_false, iff_false]
    split
    · intro e; cases e
    · split <;> intro e <;> cases e

/-- A straddle has its witnesses at the bounds: the upper bound meets the minimum and the lower
bound falls short of it. -/
theorem straddle_witnesses {r lo hi : UInt64} (k : compareBounds r .yes lo hi = .straddle) :
    Within lo hi (hi.toNat : Rat) ∧ (r.toNat : Rat) ≤ (hi.toNat : Rat) ∧
      Within lo hi (lo.toNat : Rat) ∧ (lo.toNat : Rat) < (r.toNat : Rat) := by
  unfold compareBounds at k
  by_cases h1 : hi < lo
  · simp [h1] at k
  · have lh := UInt64.not_lt.mp h1
    by_cases h2 : r ≤ lo
    · simp [h1, h2] at k
    · by_cases h3 : hi < r
      · simp [h1, h2, h3] at k
      · exact ⟨within_hi lh, (cast_le r hi).mpr (UInt64.not_lt.mp h3), within_lo lh,
          (cast_lt lo r).mpr (UInt64.not_le.mp h2)⟩

/-- The comparison without current evidence: missing when the distance is not current or not
known to be, and inconsistent on conflicting reports. -/
theorem compare_not_current (r lo hi : UInt64) (c : Fact) (k : c ≠ .yes) :
    compareBounds r c lo hi = (if c = .conflict then .inconsistent else .missing) := by
  cases c <;> simp_all [compareBounds]

/-- The minimum of a pair in a table, as a number, exists exactly when its cell is nonzero. -/
theorem cell_some (t : Table) (l f : WakeClass) :
    (∃ m, Minimum t l f m) ↔ tableCell t l f ≠ 0 := by
  rw [Ne, cell_blank, Blank]
  constructor
  · rintro ⟨m, k⟩ b; exact b m k
  · intro n; exact Classical.byContradiction fun e => n fun m k => e ⟨m, k⟩

/-- The distance test against a table: each outcome and its exact condition. -/
theorem distance_none (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) :
    assessDistance t l f c lo hi = .none ↔ Blank t l f := by
  rw [← cell_blank]
  unfold assessDistance
  by_cases z : tableCell t l f = 0
  · simp [z]
  · simp only [z, beq_iff_eq, ite_false, iff_false]
    unfold compareBounds
    cases c <;> simp only [reduceCtorEq, not_false_eq_true] <;> split <;> try (split <;> try split)
    all_goals simp

theorem distance_meets (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) :
    assessDistance t l f c lo hi = .meets ↔
      c = .yes ∧ ∃ m, Minimum t l f m ∧ AllMeet m lo hi := by
  unfold assessDistance
  by_cases z : tableCell t l f = 0
  · have b := (cell_blank t l f).mp z
    simp only [z, beq_self_eq_true, ite_true]
    constructor
    · intro e; cases e
    · rintro ⟨_, m, k, _⟩; exact (b m k).elim
  · simp only [z, beq_iff_eq, ite_false]
    have k := (cell_minimum t l f _).mp ⟨rfl, fun e => z (UInt64.toNat_inj.mp (by simpa using e))⟩
    constructor
    · intro e
      cases c <;> simp [compareBounds] at e
      exact ⟨rfl, _, k, (compare_meets _ _ _).mp (by simp [compareBounds, e])⟩
    · rintro ⟨rfl, m, k', a⟩
      rw [minimum_unique k' k] at a
      exact (compare_meets _ _ _).mpr a

theorem distance_short (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) :
    assessDistance t l f c lo hi = .short ↔
      c = .yes ∧ ∃ m, Minimum t l f m ∧ AllShort m lo hi := by
  unfold assessDistance
  by_cases z : tableCell t l f = 0
  · have b := (cell_blank t l f).mp z
    simp only [z, beq_self_eq_true, ite_true]
    constructor
    · intro e; cases e
    · rintro ⟨_, m, k, _⟩; exact (b m k).elim
  · simp only [z, beq_iff_eq, ite_false]
    have k := (cell_minimum t l f _).mp ⟨rfl, fun e => z (UInt64.toNat_inj.mp (by simpa using e))⟩
    constructor
    · intro e
      cases c <;> simp [compareBounds] at e
      exact ⟨rfl, _, k, (compare_short _ _ _).mp (by simp [compareBounds, e])⟩
    · rintro ⟨rfl, m, k', a⟩
      rw [minimum_unique k' k] at a
      exact (compare_short _ _ _).mpr a

theorem distance_straddle (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) :
    assessDistance t l f c lo hi = .straddle ↔
      c = .yes ∧ ∃ m, Minimum t l f m ∧ Straddles m lo hi := by
  unfold assessDistance
  by_cases z : tableCell t l f = 0
  · have b := (cell_blank t l f).mp z
    simp only [z, beq_self_eq_true, ite_true]
    constructor
    · intro e; cases e
    · rintro ⟨_, m, k, _⟩; exact (b m k).elim
  · simp only [z, beq_iff_eq, ite_false]
    have k := (cell_minimum t l f _).mp ⟨rfl, fun e => z (UInt64.toNat_inj.mp (by simpa using e))⟩
    constructor
    · intro e
      cases c <;> simp [compareBounds] at e
      exact ⟨rfl, _, k, (compare_straddle _ _ _).mp (by simp [compareBounds, e])⟩
    · rintro ⟨rfl, m, k', a⟩
      rw [minimum_unique k' k] at a
      exact (compare_straddle _ _ _).mpr a

theorem distance_missing (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) :
    assessDistance t l f c lo hi = .missing ↔
      (∃ m, Minimum t l f m) ∧ (c = .unknown ∨ c = .no) := by
  rw [cell_some]
  unfold assessDistance compareBounds
  by_cases z : tableCell t l f = 0
  · simp [z]
  · simp only [z, beq_iff_eq, ite_false, ne_eq, not_false_eq_true, true_and]
    cases c <;> simp
    split <;> try (split <;> try split)
    all_goals simp

theorem distance_inconsistent (t : Table) (l f : WakeClass) (c : Fact) (lo hi : UInt64) :
    assessDistance t l f c lo hi = .inconsistent ↔
      (∃ m, Minimum t l f m) ∧ (c = .conflict ∨ c = .yes ∧ hi < lo) := by
  rw [cell_some]
  unfold assessDistance
  by_cases z : tableCell t l f = 0
  · simp [z]
  · simp only [z, beq_iff_eq, ite_false, ne_eq, not_false_eq_true, true_and]
    cases c
    · simp [compareBounds]
    · rw [compare_reversed]; simp
    · simp [compareBounds]
    · simp [compareBounds]

/-! ## NOWGT -/

@[simp] theorem compare_no (r lo hi : UInt64) : compareBounds r .no lo hi = .missing := rfl
@[simp] theorem compare_unknown (r lo hi : UInt64) : compareBounds r .unknown lo hi = .missing :=
  rfl
@[simp] theorem compare_conflict (r lo hi : UInt64) :
    compareBounds r .conflict lo hi = .inconsistent := rfl

theorem nowgt_toNat : nowgtMinimum.toNat = 10000 := rfl

theorem nowgt_required (leader follower c : Fact) (lo hi : UInt64) (k : Displayed leader follower) :
    assessNowgt leader follower c lo hi = compareBounds nowgtMinimum c lo hi := by
  unfold assessNowgt
  rcases k with k | k <;> simp [k]

theorem nowgt_none (leader follower c : Fact) (lo hi : UInt64) :
    assessNowgt leader follower c lo hi = .none ↔ leader = .no ∧ follower = .no := by
  unfold assessNowgt compareBounds
  cases leader <;> cases follower <;> cases c <;> simp <;>
    (try split) <;> (try split) <;> (try split) <;> simp

theorem nowgt_missing (leader follower c : Fact) (lo hi : UInt64) :
    assessNowgt leader follower c lo hi = .missing ↔
      (¬ Displayed leader follower ∧ leader ≠ .conflict ∧ follower ≠ .conflict ∧
          ¬ (leader = .no ∧ follower = .no)) ∨
        (Displayed leader follower ∧ (c = .unknown ∨ c = .no)) := by
  unfold assessNowgt compareBounds Displayed
  cases leader <;> cases follower <;> cases c <;> simp <;>
    (try split) <;> (try split) <;> (try split) <;> simp

theorem nowgt_inconsistent (leader follower c : Fact) (lo hi : UInt64) :
    assessNowgt leader follower c lo hi = .inconsistent ↔
      (¬ Displayed leader follower ∧ (leader = .conflict ∨ follower = .conflict)) ∨
        (Displayed leader follower ∧ (c = .conflict ∨ c = .yes ∧ hi < lo)) := by
  unfold assessNowgt Displayed
  cases leader <;> cases follower <;> cases c <;> simp [compareBounds] <;>
    (try split) <;> (try split) <;> simp_all

theorem nowgt_meets (leader follower c : Fact) (lo hi : UInt64) :
    assessNowgt leader follower c lo hi = .meets ↔
      Displayed leader follower ∧ c = .yes ∧ AllMeet 10000 lo hi := by
  unfold assessNowgt Displayed
  cases leader <;> cases follower <;> cases c <;> simp [compare_meets, nowgt_toNat]

theorem nowgt_short (leader follower c : Fact) (lo hi : UInt64) :
    assessNowgt leader follower c lo hi = .short ↔
      Displayed leader follower ∧ c = .yes ∧ AllShort 10000 lo hi := by
  unfold assessNowgt Displayed
  cases leader <;> cases follower <;> cases c <;> simp [compare_short, nowgt_toNat]

theorem nowgt_straddle (leader follower c : Fact) (lo hi : UInt64) :
    assessNowgt leader follower c lo hi = .straddle ↔
      Displayed leader follower ∧ c = .yes ∧ Straddles 10000 lo hi := by
  unfold assessNowgt Displayed
  cases leader <;> cases follower <;> cases c <;> simp [compare_straddle, nowgt_toNat]

/-! ## The on-approach test -/

theorem approach_inconsistent (behind same parallel : Fact) (gap : UInt64) (over : Fact) :
    assessApproach behind same parallel gap over = .inconsistent ↔
      ¬ Settled behind same parallel over := by
  unfold assessApproach Settled
  cases behind <;> cases same <;> cases parallel <;> cases over <;> simp <;>
    (try split) <;> (try split) <;> (try split) <;> simp_all

theorem approach_not_applicable (behind same parallel : Fact) (gap : UInt64) (over : Fact) :
    assessApproach behind same parallel gap over = .notApplicable ↔
      Settled behind same parallel over ∧ (behind = .no ∨ FarRunway same parallel gap) := by
  unfold assessApproach Settled FarRunway
  cases behind <;> cases same <;> cases parallel <;> cases over <;>
    simp <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;> omega

theorem approach_applies (behind same parallel : Fact) (gap : UInt64) (over : Fact) :
    assessApproach behind same parallel gap over = .applies ↔
      Settled behind same parallel over ∧ behind = .yes ∧ NearRunway same parallel gap ∧
        over = .yes := by
  unfold assessApproach NearRunway Settled
  cases behind <;> cases same <;> cases parallel <;> cases over <;>
    simp <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;> omega

theorem approach_not_at_threshold (behind same parallel : Fact) (gap : UInt64) (over : Fact) :
    assessApproach behind same parallel gap over = .notAtThreshold ↔
      Settled behind same parallel over ∧ behind = .yes ∧ NearRunway same parallel gap ∧
        over = .no := by
  unfold assessApproach NearRunway Settled
  cases behind <;> cases same <;> cases parallel <;> cases over <;>
    simp <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;> omega

/-- The on-approach test is unknown exactly when no fact is in conflict, no known fact excludes
the table, and a fact that it needs is unknown. -/
theorem approach_unknown (behind same parallel : Fact) (gap : UInt64) (over : Fact) :
    assessApproach behind same parallel gap over = .unknown ↔
      Settled behind same parallel over ∧ ¬ (behind = .no ∨ FarRunway same parallel gap) ∧
        ¬ (behind = .yes ∧ NearRunway same parallel gap ∧ (over = .yes ∨ over = .no)) := by
  unfold assessApproach Settled FarRunway NearRunway
  cases behind <;> cases same <;> cases parallel <;> cases over <;>
    simp <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;> omega

/-! ## Grades -/

theorem Grade.rank_inj {g k : Grade} : g.rank = k.rank ↔ g = k := by
  cases g <;> cases k <;> decide

/-- The worse of two grades is the one of greater rank, which fixes every combination. -/
theorem Grade.worse_rank (g k : Grade) : (g.worse k).rank = max g.rank k.rank := by
  cases g <;> cases k <;> decide

theorem Grade.worse_met (g k : Grade) : g.worse k = .met ↔ g = .met ∧ k = .met := by
  cases g <;> cases k <;> decide

theorem Grade.worse_failed (g k : Grade) : g.worse k = .failed ↔ g = .failed ∨ k = .failed := by
  cases g <;> cases k <;> decide

theorem factGrade_met (x : Fact) : factGrade x = .met ↔ x = .yes := by cases x <;> decide

theorem factGrade_failed (x : Fact) : factGrade x = .failed ↔ x = .no := by cases x <;> decide

theorem factGrade_unknown (x : Fact) : factGrade x = .unknown ↔ x = .unknown := by
  cases x <;> decide

theorem factGrade_inconsistent (x : Fact) : factGrade x = .inconsistent ↔ x = .conflict := by
  cases x <;> decide

theorem absentGrade_met (x : Fact) : absentGrade x = .met ↔ x = .no := by cases x <;> decide

theorem absentGrade_unknown (x : Fact) : absentGrade x = .unknown ↔ x = .unknown := by
  cases x <;> decide

theorem absentGrade_inconsistent (x : Fact) : absentGrade x = .inconsistent ↔ x = .conflict := by
  cases x <;> decide

theorem absentGrade_failed (x : Fact) : absentGrade x = .failed ↔ x = .yes := by
  cases x <;> decide

theorem substitutable_iff (c : Clause) : c.substitutable = true ↔ Substitutable c := by
  cases c <;> simp [Clause.substitutable, Substitutable]

theorem timing_met (e a : Fact) : timingGrade e a = .met ↔ e = .yes := by
  cases e <;> cases a <;> decide

theorem timing_failed (e a : Fact) : timingGrade e a = .failed ↔ e = .no ∧ a = .yes := by
  cases e <;> cases a <;> decide

theorem timing_pending (e a : Fact) : timingGrade e a = .pending ↔ e = .no ∧ a = .no := by
  cases e <;> cases a <;> decide

theorem timing_unknown (e a : Fact) :
    timingGrade e a = .unknown ↔ e = .unknown ∨ e = .no ∧ a = .unknown := by
  cases e <;> cases a <;> decide

theorem timing_inconsistent (e a : Fact) :
    timingGrade e a = .inconsistent ↔ e = .conflict ∨ e = .no ∧ a = .conflict := by
  cases e <;> cases a <;> decide

/-! ## Radar substitution -/

open Classical in
theorem substitution_clause (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    (assessSubstitution c l f m a e b).clause =
      if Substitutable c then .met else .failed := by
  simp only [assessSubstitution]
  by_cases k : Substitutable c
  · rw [ite_eq_left ((substitutable_iff c).mpr k), ite_eq_left k]
  · rw [ite_eq_right (fun x => k ((substitutable_iff c).mp x)), ite_eq_right k]

open Classical in
theorem substitution_cell (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    (assessSubstitution c l f m a e b).cell =
      if ∃ n, Table551 l f n then .met else .failed := by
  have := cell_some .directlyBehind l f
  simp only [Minimum, tableCell] at this
  simp only [assessSubstitution]
  by_cases k : ∃ n, Table551 l f n
  · rw [ite_eq_left k, ite_eq_right (by simpa using this.mp k)]
  · rw [ite_eq_right k, ite_eq_left (by simpa using fun z => k (this.mpr z))]

/-- The radar substitution is met exactly when the clause is 3-9-6(f), (g), or (h), the pair has
a cell in Table 5-5-1, the radar method applies and is authorized, and separation was
established no later than the follower became airborne. -/
theorem substitution_met (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    (assessSubstitution c l f m a e b).overall = .met ↔
      Substitutable c ∧ (∃ n, Table551 l f n) ∧ m = .yes ∧ a = .yes ∧ e = .yes := by
  have hc := substitution_clause c l f m a e b
  have hk := substitution_cell c l f m a e b
  simp only [assessSubstitution] at hc hk ⊢
  rw [hc, hk]
  simp only [Grade.worse_met, factGrade_met, timing_met]
  by_cases k1 : Substitutable c <;> by_cases k2 : ∃ n, Table551 l f n <;> simp [k1, k2]

/-- The radar substitution fails exactly when one of its findings fails. -/
theorem substitution_failed (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    (assessSubstitution c l f m a e b).overall = .failed ↔
      ¬ Substitutable c ∨ ¬ (∃ n, Table551 l f n) ∨ m = .no ∨ a = .no ∨ (e = .no ∧ b = .yes) := by
  have hc := substitution_clause c l f m a e b
  have hk := substitution_cell c l f m a e b
  simp only [assessSubstitution] at hc hk ⊢
  rw [hc, hk]
  simp only [Grade.worse_failed, factGrade_failed, timing_failed]
  by_cases k1 : Substitutable c <;> by_cases k2 : ∃ n, Table551 l f n <;> simp [k1, k2]

/-- The method, authorization, and timing findings, and the overall grade as the finding of
greatest rank. -/
theorem substitution_findings (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    (assessSubstitution c l f m a e b).method = factGrade m ∧
      (assessSubstitution c l f m a e b).authorization = factGrade a ∧
      (assessSubstitution c l f m a e b).timing = timingGrade e b ∧
      (assessSubstitution c l f m a e b).overall.rank =
        max (assessSubstitution c l f m a e b).clause.rank
          (max (assessSubstitution c l f m a e b).cell.rank
            (max (factGrade m).rank (max (factGrade a).rank (timingGrade e b).rank))) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [assessSubstitution, Grade.worse_rank]

/-- The overall substitution is pending exactly when every finding is met but the timing, which
waits for a follower that has not become airborne. -/
theorem substitution_pending (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    (assessSubstitution c l f m a e b).overall = .pending ↔
      Substitutable c ∧ (∃ n, Table551 l f n) ∧ m = .yes ∧ a = .yes ∧ e = .no ∧ b = .no := by
  have hc := substitution_clause c l f m a e b
  have hk := substitution_cell c l f m a e b
  simp only [assessSubstitution] at hc hk ⊢
  rw [hc, hk]
  by_cases k1 : Substitutable c <;> by_cases k2 : ∃ n, Table551 l f n <;>
    cases m <;> cases a <;> cases e <;> cases b <;>
    simp [k1, k2, Grade.worse, factGrade, timingGrade]

/-- The overall substitution is inconsistent exactly when no finding fails and a fact that a
finding reads is in conflict. -/
theorem substitution_inconsistent (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    (assessSubstitution c l f m a e b).overall = .inconsistent ↔
      Substitutable c ∧ (∃ n, Table551 l f n) ∧ m ≠ .no ∧ a ≠ .no ∧ ¬ (e = .no ∧ b = .yes) ∧
        (m = .conflict ∨ a = .conflict ∨ e = .conflict ∨ (e = .no ∧ b = .conflict)) := by
  have hc := substitution_clause c l f m a e b
  have hk := substitution_cell c l f m a e b
  simp only [assessSubstitution] at hc hk ⊢
  rw [hc, hk]
  by_cases k1 : Substitutable c <;> by_cases k2 : ∃ n, Table551 l f n <;>
    cases m <;> cases a <;> cases e <;> cases b <;>
    simp [k1, k2, Grade.worse, factGrade, timingGrade]

/-- The overall substitution is unknown exactly when no finding fails or is inconsistent and a
fact that a finding reads is unknown. -/
theorem substitution_unknown (c : Clause) (l f : WakeClass) (m a e b : Fact) :
    (assessSubstitution c l f m a e b).overall = .unknown ↔
      Substitutable c ∧ (∃ n, Table551 l f n) ∧ m ≠ .no ∧ a ≠ .no ∧ ¬ (e = .no ∧ b = .yes) ∧
        ¬ (m = .conflict ∨ a = .conflict ∨ e = .conflict ∨ (e = .no ∧ b = .conflict)) ∧
        (m = .unknown ∨ a = .unknown ∨ e = .unknown ∨ (e = .no ∧ b = .unknown)) := by
  have hc := substitution_clause c l f m a e b
  have hk := substitution_cell c l f m a e b
  simp only [assessSubstitution] at hc hk ⊢
  rw [hc, hk]
  by_cases k1 : Substitutable c <;> by_cases k2 : ∃ n, Table551 l f n <;>
    cases m <;> cases a <;> cases e <;> cases b <;>
    simp [k1, k2, Grade.worse, factGrade, timingGrade]

/-! ## The parallel procedure -/

theorem lt700 (gap : UInt64) : gap < 700 ↔ gap.toNat < 700 := UInt64.lt_iff_toNat_lt

theorem lt2500 (gap : UInt64) : gap < 2500 ↔ gap.toNat < 2500 := UInt64.lt_iff_toNat_lt

theorem geometry_single (gap : UInt64) : geometryOf gap = .single ↔ gap.toNat < 700 := by
  simp only [geometryOf, lt700, lt2500]
  split <;> (try split) <;> simp_all <;> omega

theorem geometry_procedure (gap : UInt64) :
    geometryOf gap = .procedure ↔ 700 ≤ gap.toNat ∧ gap.toNat < 2500 := by
  simp only [geometryOf, lt700, lt2500]
  split <;> (try split) <;> simp_all <;> omega

theorem geometry_wide (gap : UInt64) : geometryOf gap = .wide ↔ 2500 ≤ gap.toNat := by
  simp only [geometryOf, lt700, lt2500]
  split <;> (try split) <;> simp_all <;> omega

/-- The parallel procedure is met exactly when the pair is I following E, the departures are
parallel, the centerline gap is from 700 feet to under 2500 feet, the caution and the
instructions for lateral separation were issued, and no instruction let the follower pass
behind. -/
theorem parallel_met (l f : WakeClass) (p : Fact) (gap : UInt64) (c i b : Fact) :
    assessParallel l f p gap c i b = .met ↔
      l = .E ∧ f = .I ∧ p = .yes ∧ 700 ≤ gap.toNat ∧ gap.toNat < 2500 ∧ c = .yes ∧ i = .yes ∧
        b = .no := by
  unfold assessParallel
  by_cases k : l = .E ∧ f = .I
  · obtain ⟨rfl, rfl⟩ := k
    cases p <;> simp
    by_cases g : geometryOf gap = .procedure
    · obtain ⟨g1, g2⟩ := (geometry_procedure gap).mp g
      simp [g, g1, g2, Grade.worse_met, factGrade_met, absentGrade_met]
    · have n := mt (geometry_procedure gap).mpr g
      simp only [g, ite_false]
      constructor
      · intro e; cases e
      · rintro ⟨g1, g2, _⟩; exact absurd ⟨g1, g2⟩ n
  · have : (l == .E && f == .I) = false := by
      cases l <;> cases f <;> simp_all
    simp only [this, Bool.false_eq_true, ite_false]
    constructor
    · intro e; cases e
    · rintro ⟨rfl, rfl, _⟩; exact absurd ⟨rfl, rfl⟩ k

/-- The parallel procedure is out of scope exactly when the pair is not I following E, the
departures are not parallel, or the gap lies outside 700 feet to under 2500 feet. -/
theorem parallel_out (l f : WakeClass) (p : Fact) (gap : UInt64) (c i b : Fact) :
    assessParallel l f p gap c i b = .outOfScope ↔
      ¬ (l = .E ∧ f = .I) ∨ p = .no ∨ (p = .yes ∧ ¬ (700 ≤ gap.toNat ∧ gap.toNat < 2500)) := by
  unfold assessParallel
  by_cases k : l = .E ∧ f = .I
  · obtain ⟨rfl, rfl⟩ := k
    cases p <;> simp
    by_cases g : geometryOf gap = .procedure
    · obtain ⟨g1, g2⟩ := (geometry_procedure gap).mp g
      simp only [g, g1]
      unfold Grade.worse factGrade absentGrade
      cases c <;> cases i <;> cases b <;> simp [g2]
    · have n := mt (geometry_procedure gap).mpr g
      simp only [g]
      exact ⟨fun _ h => Nat.le_of_not_lt fun h2 => n ⟨h, h2⟩, fun _ e => absurd e id⟩
  · have : (l == .E && f == .I) = false := by
      cases l <;> cases f <;> simp_all
    simp [this, k]

/-- Within its scope, the parallel procedure's grade is the worst of the caution, the lateral
instructions, and the absence of instructions to pass behind. -/
theorem parallel_in_scope (gap : UInt64) (c i b : Fact) (g1 : 700 ≤ gap.toNat)
    (g2 : gap.toNat < 2500) :
    assessParallel .E .I .yes gap c i b =
      (factGrade c).worse ((factGrade i).worse (absentGrade b)) := by
  have g : geometryOf gap = .procedure := (geometry_procedure gap).mpr ⟨g1, g2⟩
  simp [assessParallel, g]

theorem parallel_failed (l f : WakeClass) (p : Fact) (gap : UInt64) (c i b : Fact) :
    assessParallel l f p gap c i b = .failed ↔
      l = .E ∧ f = .I ∧ p = .yes ∧ 700 ≤ gap.toNat ∧ gap.toNat < 2500 ∧
        (c = .no ∨ i = .no ∨ b = .yes) := by
  by_cases k : l = .E ∧ f = .I
  · obtain ⟨rfl, rfl⟩ := k
    by_cases r : 700 ≤ gap.toNat ∧ gap.toNat < 2500
    · cases p
      all_goals first
        | (rw [parallel_in_scope gap c i b r.1 r.2, Grade.worse_failed, Grade.worse_failed,
            factGrade_failed, factGrade_failed, absentGrade_failed]; simp [r])
        | simp [assessParallel]
    · have g : geometryOf gap ≠ .procedure := fun g => r ((geometry_procedure gap).mp g)
      cases p <;> simp [assessParallel, g] <;> (intro h1 h2; exact absurd ⟨h1, h2⟩ r)
  · have : (l == .E && f == .I) = false := by cases l <;> cases f <;> simp_all
    simp only [assessParallel, this, Bool.false_eq_true, ite_false]
    constructor
    · intro e; cases e
    · rintro ⟨rfl, rfl, _⟩; exact absurd ⟨rfl, rfl⟩ k

theorem parallel_unknown (l f : WakeClass) (p : Fact) (gap : UInt64) (c i b : Fact) :
    assessParallel l f p gap c i b = .unknown ↔
      l = .E ∧ f = .I ∧
        (p = .unknown ∨ p = .yes ∧ 700 ≤ gap.toNat ∧ gap.toNat < 2500 ∧
          ¬ (c = .no ∨ i = .no ∨ b = .yes) ∧ ¬ (c = .conflict ∨ i = .conflict ∨ b = .conflict) ∧
          (c = .unknown ∨ i = .unknown ∨ b = .unknown)) := by
  by_cases k : l = .E ∧ f = .I
  · obtain ⟨rfl, rfl⟩ := k
    by_cases r : 700 ≤ gap.toNat ∧ gap.toNat < 2500
    · cases p
      all_goals first
        | (rw [parallel_in_scope gap c i b r.1 r.2]
           unfold Grade.worse factGrade absentGrade
           cases c <;> cases i <;> cases b <;> simp [r])
        | simp [assessParallel]
    · have g : geometryOf gap ≠ .procedure := fun g => r ((geometry_procedure gap).mp g)
      cases p <;> simp [assessParallel, g] <;> (intro h1 h2; exact absurd ⟨h1, h2⟩ r)
  · have : (l == .E && f == .I) = false := by cases l <;> cases f <;> simp_all
    simp only [assessParallel, this, Bool.false_eq_true, ite_false]
    constructor
    · intro e; cases e
    · rintro ⟨rfl, rfl, _⟩; exact absurd ⟨rfl, rfl⟩ k

theorem parallel_inconsistent (l f : WakeClass) (p : Fact) (gap : UInt64) (c i b : Fact) :
    assessParallel l f p gap c i b = .inconsistent ↔
      l = .E ∧ f = .I ∧
        (p = .conflict ∨ p = .yes ∧ 700 ≤ gap.toNat ∧ gap.toNat < 2500 ∧
          ¬ (c = .no ∨ i = .no ∨ b = .yes) ∧ (c = .conflict ∨ i = .conflict ∨ b = .conflict)) := by
  by_cases k : l = .E ∧ f = .I
  · obtain ⟨rfl, rfl⟩ := k
    by_cases r : 700 ≤ gap.toNat ∧ gap.toNat < 2500
    · cases p
      all_goals first
        | (rw [parallel_in_scope gap c i b r.1 r.2]
           unfold Grade.worse factGrade absentGrade
           cases c <;> cases i <;> cases b <;> simp [r])
        | simp [assessParallel]
    · have g : geometryOf gap ≠ .procedure := fun g => r ((geometry_procedure gap).mp g)
      cases p <;> simp [assessParallel, g] <;> (intro h1 h2; exact absurd ⟨h1, h2⟩ r)
  · have : (l == .E && f == .I) = false := by cases l <;> cases f <;> simp_all
    simp only [assessParallel, this, Bool.false_eq_true, ite_false]
    constructor
    · intro e; cases e
    · rintro ⟨rfl, rfl, _⟩; exact absurd ⟨rfl, rfl⟩ k

/-! ## Notification -/

theorem notified_iff (a v : UInt64) (obs : List Note) :
    obs.any (isSpecific a v) = true ↔ Notified a v obs := by
  simp only [List.any_eq_true, Notified, Specific, isSpecific, Bool.and_eq_true, beq_iff_eq,
    and_assoc]

/-- The notification finding: met with a specific notification at the check, and otherwise
pending while the opportunity is open, failed on a complete record after it closed, unknown when
the closed record is incomplete or a fact is unknown, inconsistent on conflicting reports, and out
of scope when no hold is necessary. -/
theorem notice_met (need : Fact) (n : Bool) (o c : Fact) :
    assessNotice need n o c = .met ↔ need = .yes ∧ n = true := by
  cases need <;> cases n <;> cases o <;> cases c <;> decide

theorem notice_pending (need : Fact) (n : Bool) (o c : Fact) :
    assessNotice need n o c = .pending ↔ need = .yes ∧ n = false ∧ o = .yes := by
  cases need <;> cases n <;> cases o <;> cases c <;> decide

theorem notice_failed (need : Fact) (n : Bool) (o c : Fact) :
    assessNotice need n o c = .failed ↔ need = .yes ∧ n = false ∧ o = .no ∧ c = .yes := by
  cases need <;> cases n <;> cases o <;> cases c <;> decide

theorem notice_unknown (need : Fact) (n : Bool) (o c : Fact) :
    assessNotice need n o c = .unknown ↔
      need = .unknown ∨
        need = .yes ∧ n = false ∧ (o = .unknown ∨ o = .no ∧ (c = .no ∨ c = .unknown)) := by
  cases need <;> cases n <;> cases o <;> cases c <;> decide

theorem notice_inconsistent (need : Fact) (n : Bool) (o c : Fact) :
    assessNotice need n o c = .inconsistent ↔
      need = .conflict ∨ need = .yes ∧ n = false ∧ (o = .conflict ∨ o = .no ∧ c = .conflict) := by
  cases need <;> cases n <;> cases o <;> cases c <;> decide

theorem notice_out (need : Fact) (n : Bool) (o c : Fact) :
    assessNotice need n o c = .outOfScope ↔ need = .no := by
  cases need <;> cases n <;> cases o <;> cases c <;> decide

/-- A notification observed at the check keeps the finding met when more observations arrive. -/
theorem notice_extend (a v : UInt64) (need o c : Fact) (later obs : List Note)
    (k : assessNotice need (obs.any (isSpecific a v)) o c = .met) :
    assessNotice need ((later ++ obs).any (isSpecific a v)) o c = .met := by
  rw [notice_met] at k ⊢
  refine ⟨k.1, ?_⟩
  rw [List.any_append, k.2, Bool.or_true]

end Demos.ATC.RadarWake
