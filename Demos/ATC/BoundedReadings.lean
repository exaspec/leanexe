module

public import Demos.ATC.Findings

@[expose] public section

/-! Readings of a closed interval of distances with one possibly missing fact.  The host knows that
a distance lies between two whole numbers of feet, `lo` and `hi`, and knows a Boolean fact, such as
whether the controller can judge distances by landmarks, or does not know it.  It tests the
interval's ends under each value of the fact consistent with the observation and folds
`Demos.ATC.Findings.combine` from 5 over the test words, in the order of `pairs`.

For a predicate `P` on a rational distance and a value of the fact, monotone in the distance under
each value of the fact, and a test whose word at every whole distance and value of the fact is 1
when `P` holds and 2 when it fails, `evaluate_exact` proves that the code satisfies `Reads`, which
gives the meaning of each code in terms of `P` at every rational distance in the interval under
every value of the fact consistent with the observation.  Either value of the fact may be the easier
one.  The test's distance is any word, read as its value in feet, and the interval's ends are read
the same way.  A test that returns another word, such as 0 for a malformed input, is outside the
theorem, and the fold passes that word on. -/

namespace Demos.ATC.BoundedReadings

open Demos.ATC.Findings

/-- The distances that the host tests: none when `hi < lo`, `[lo]` when `lo = hi`, and `[lo, hi]`
otherwise. -/
def distances (lo hi : UInt64) : List UInt64 :=
  if lo > hi then [] else if lo = hi then [lo] else [lo, hi]

/-- The values of the fact that the host tests: both, false first, when the fact is missing, and
the stated value otherwise. -/
def facts : Option Bool → List Bool
  | none => [false, true]
  | some b => [b]

/-- The tested pairs in the host's order: each distance in order, with each value of the fact in
order. -/
def pairs (lo hi : UInt64) (observation : Option Bool) : List (UInt64 × Bool) :=
  (distances lo hi).flatMap fun d => (facts observation).map fun b => (d, b)

/-- The host's code: `Demos.ATC.Findings.combine` folded from 5 over the test results of the tested
pairs, in order. -/
def evaluate (lo hi : UInt64) (observation : Option Bool) (test : UInt64 → Bool → UInt64) :
    UInt64 :=
  (pairs lo hi observation).foldl (fun prior p => combine prior (test p.1 p.2)) 5

/-- A possibility that fits the input: a rational distance in the closed interval and a value of
the fact consistent with the observation. -/
def Fits (lo hi : UInt64) (observation : Option Bool) (x : Rat) (b : Bool) : Prop :=
  (lo.toNat : Rat) ≤ x ∧ x ≤ (hi.toNat : Rat) ∧ (observation = none ∨ observation = some b)

/-- The meaning of a code `r` for the possibilities that fit the input and a predicate `P`: 5
exactly when none fits, 1 exactly when some fit and `P` holds for every one, 2 exactly when some fit
and `P` fails for every one, 4 exactly when `P` holds for one that fits and fails for another, and
no code but these. -/
structure Reads (lo hi : UInt64) (observation : Option Bool) (P : Rat → Bool → Prop) (r : UInt64) :
    Prop where
  inconsistent : r = 5 ↔ ¬ ∃ x b, Fits lo hi observation x b
  met : r = 1 ↔ (∃ x b, Fits lo hi observation x b) ∧ ∀ x b, Fits lo hi observation x b → P x b
  failed : r = 2 ↔
    (∃ x b, Fits lo hi observation x b) ∧ ∀ x b, Fits lo hi observation x b → ¬ P x b
  unknown : r = 4 ↔
    (∃ x b, Fits lo hi observation x b ∧ P x b) ∧ ∃ x b, Fits lo hi observation x b ∧ ¬ P x b
  codes : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5

/-! The tested pairs and the fitting possibilities. -/

theorem mem_distances {lo hi d : UInt64} :
    d ∈ distances lo hi ↔ lo ≤ hi ∧ (d = lo ∨ d = hi) := by
  unfold distances
  by_cases h : lo > hi
  · rw [ite_eq_left h]
    simp only [List.not_mem_nil, false_iff]
    exact fun ⟨le, _⟩ => absurd le (UInt64.not_le.mpr h)
  · rw [ite_eq_right h]
    have le : lo ≤ hi := UInt64.not_lt.mp h
    by_cases e : lo = hi
    · rw [ite_eq_left e]
      subst e
      simp
    · rw [ite_eq_right e]
      simp [le]

theorem mem_facts {observation : Option Bool} {b : Bool} :
    b ∈ facts observation ↔ observation = none ∨ observation = some b := by
  cases observation with
  | none => cases b <;> simp [facts]
  | some c => cases b <;> cases c <;> simp [facts]

theorem mem_pairs {lo hi d : UInt64} {observation : Option Bool} {b : Bool} :
    (d, b) ∈ pairs lo hi observation ↔
      lo ≤ hi ∧ (d = lo ∨ d = hi) ∧ (observation = none ∨ observation = some b) := by
  simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨d', hd, b', hb, rfl, rfl⟩
    exact ⟨(mem_distances.mp hd).1, (mem_distances.mp hd).2, mem_facts.mp hb⟩
  · rintro ⟨le, hd, hb⟩
    exact ⟨d, mem_distances.mpr ⟨le, hd⟩, b, mem_facts.mpr hb, rfl, rfl⟩

theorem cast_le {a b : UInt64} : (a.toNat : Rat) ≤ (b.toNat : Rat) ↔ a ≤ b := by
  rw [Rat.natCast_le_natCast, UInt64.le_iff_toNat_le]

/-- Every tested pair is a possibility that fits. -/
theorem fits_of_mem {lo hi : UInt64} {observation : Option Bool} {p : UInt64 × Bool}
    (h : p ∈ pairs lo hi observation) : Fits lo hi observation (p.1.toNat : Rat) p.2 := by
  obtain ⟨le, hd, hb⟩ := mem_pairs.mp h
  refine ⟨?_, ?_, hb⟩
  · rcases hd with e | e
    · rw [e]; exact Rat.le_refl
    · rw [e]; exact cast_le.mpr le
  · rcases hd with e | e
    · rw [e]; exact cast_le.mpr le
    · rw [e]; exact Rat.le_refl

theorem fits_le {lo hi : UInt64} {observation : Option Bool} {x : Rat} {b : Bool}
    (h : Fits lo hi observation x b) : lo ≤ hi :=
  cast_le.mp (Rat.le_trans h.1 h.2.1)

/-- Some possibility fits exactly when the interval is not reversed. -/
theorem exists_fits {lo hi : UInt64} {observation : Option Bool} :
    (∃ x b, Fits lo hi observation x b) ↔ lo ≤ hi := by
  constructor
  · rintro ⟨x, b, h⟩
    exact fits_le h
  · intro le
    refine ⟨lo.toNat, observation.getD false, Rat.le_refl, cast_le.mpr le, ?_⟩
    cases observation <;> simp

theorem pairs_eq_nil {lo hi : UInt64} {observation : Option Bool} :
    pairs lo hi observation = [] ↔ ¬ lo ≤ hi := by
  constructor
  · intro e le
    have := mem_pairs (d := lo) (observation := observation)
      (b := observation.getD false) |>.mpr ⟨le, .inl rfl, by cases observation <;> simp⟩
    rw [e] at this
    exact List.not_mem_nil this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨d, b⟩ m
    exact h (mem_pairs.mp m).1

variable {P : Rat → Bool → Prop}

/-- With `P` monotone in the distance, `P` holds at every tested pair exactly when it holds for
every possibility that fits: the low end of the interval bounds every fitting distance below. -/
theorem all_tested (mono : ∀ b x y, P x b → x ≤ y → P y b) {lo hi : UInt64}
    {observation : Option Bool} :
    (∀ p ∈ pairs lo hi observation, P (p.1.toNat : Rat) p.2) ↔
      ∀ x b, Fits lo hi observation x b → P x b := by
  constructor
  · intro h x b f
    have m : (lo, b) ∈ pairs lo hi observation := mem_pairs.mpr ⟨fits_le f, .inl rfl, f.2.2⟩
    exact mono b _ x (h _ m) f.1
  · exact fun h p m => h _ _ (fits_of_mem m)

/-- With `P` monotone in the distance, `P` fails at every tested pair exactly when it fails for
every possibility that fits: the high end of the interval bounds every fitting distance above. -/
theorem none_tested (mono : ∀ b x y, P x b → x ≤ y → P y b) {lo hi : UInt64}
    {observation : Option Bool} :
    (∀ p ∈ pairs lo hi observation, ¬ P (p.1.toNat : Rat) p.2) ↔
      ∀ x b, Fits lo hi observation x b → ¬ P x b := by
  constructor
  · intro h x b f hp
    have m : (hi, b) ∈ pairs lo hi observation := mem_pairs.mpr ⟨fits_le f, .inr rfl, f.2.2⟩
    exact h _ m (mono b x _ hp f.2.1)
  · exact fun h p m => h _ _ (fits_of_mem m)

theorem lo_mem {lo hi : UInt64} {observation : Option Bool} {x : Rat} {b : Bool}
    (f : Fits lo hi observation x b) : (lo, b) ∈ pairs lo hi observation :=
  mem_pairs.mpr ⟨fits_le f, .inl rfl, f.2.2⟩

theorem hi_mem {lo hi : UInt64} {observation : Option Bool} {x : Rat} {b : Bool}
    (f : Fits lo hi observation x b) : (hi, b) ∈ pairs lo hi observation :=
  mem_pairs.mpr ⟨fits_le f, .inr rfl, f.2.2⟩

/-- With `P` monotone in the distance, `P` holds at some tested pair exactly when it holds for some
possibility that fits: the high end of the interval bounds every fitting distance above. -/
theorem some_tested (mono : ∀ b x y, P x b → x ≤ y → P y b) {lo hi : UInt64}
    {observation : Option Bool} :
    (∃ p ∈ pairs lo hi observation, P (p.1.toNat : Rat) p.2) ↔
      ∃ x b, Fits lo hi observation x b ∧ P x b :=
  ⟨fun ⟨_, m, h⟩ => ⟨_, _, fits_of_mem m, h⟩,
    fun ⟨x, b, f, h⟩ => ⟨_, hi_mem f, mono b x _ h f.2.1⟩⟩

/-- With `P` monotone in the distance, `P` fails at some tested pair exactly when it fails for some
possibility that fits: the low end of the interval bounds every fitting distance below. -/
theorem some_not_tested (mono : ∀ b x y, P x b → x ≤ y → P y b) {lo hi : UInt64}
    {observation : Option Bool} :
    (∃ p ∈ pairs lo hi observation, ¬ P (p.1.toNat : Rat) p.2) ↔
      ∃ x b, Fits lo hi observation x b ∧ ¬ P x b :=
  ⟨fun ⟨_, m, h⟩ => ⟨_, _, fits_of_mem m, h⟩,
    fun ⟨_, b, f, h⟩ => ⟨_, lo_mem f, fun g => h (mono b _ _ g f.1)⟩⟩

/-! The fold. -/

/-- The outcome of a test word: met for 1 and failed otherwise. -/
def outcome (v : UInt64) : Outcome := if v = 1 then .met else .failed

theorem outcome_eq_met (v : UInt64) : outcome v = .met ↔ v = 1 := by
  unfold outcome
  split <;> simp_all

theorem outcome_eq_failed (v : UInt64) : outcome v = .failed ↔ v ≠ 1 := by
  unfold outcome
  split <;> simp_all

/-- The fold of `Demos.ATC.Findings.combine` over outcomes that are met or failed as a predicate
`Q` holds or fails: 5 exactly for the empty list, 1 or 2 exactly when `Q` holds or fails throughout
a nonempty list, 4 exactly when it holds for one and fails for another, and no other code. -/
theorem result_map {α : Type} (ps : List α) {f : α → Outcome} {Q : α → Prop}
    (met : ∀ p, f p = .met ↔ Q p) (failed : ∀ p, f p = .failed ↔ ¬ Q p) :
    (result (ps.map f) = 5 ↔ ps = []) ∧
    (result (ps.map f) = 1 ↔ ps ≠ [] ∧ ∀ p ∈ ps, Q p) ∧
    (result (ps.map f) = 2 ↔ ps ≠ [] ∧ ∀ p ∈ ps, ¬ Q p) ∧
    (result (ps.map f) = 4 ↔ (∃ p ∈ ps, Q p) ∧ ∃ p ∈ ps, ¬ Q p) ∧
    (result (ps.map f) = 1 ∨ result (ps.map f) = 2 ∨ result (ps.map f) = 4 ∨
      result (ps.map f) = 5) := by
  obtain ⟨one, five, empty, uniform⟩ := characterize (ps.map f)
  have three : result (ps.map f) ≠ 3 := fun e => by
    obtain ⟨ne, all⟩ := (uniform .pending).mp e
    obtain ⟨_, m⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp m
    have h := all _ m
    have := met p
    have := failed p
    simp_all
  refine ⟨by simp [empty], ?_, ?_, ?_, by grind⟩
  · rw [show (1 : UInt64) = code .met from rfl, uniform]
    simp [Uniform, met]
  · rw [show (2 : UInt64) = code .failed from rfl, uniform]
    simp [Uniform, failed]
  · rw [unknown_iff, Disagree]
    constructor
    · rintro ⟨_, ma, _, mc, ne⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ma
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mc
      by_cases h : Q p
      · exact ⟨⟨p, hp, h⟩, q, hq, fun g => ne (((met p).mpr h).trans ((met q).mpr g).symm)⟩
      · exact ⟨⟨q, hq, Classical.byContradiction fun g =>
          ne (((failed p).mpr h).trans ((failed q).mpr g).symm)⟩, p, hp, h⟩
    · rintro ⟨⟨p, hp, h⟩, q, hq, g⟩
      refine ⟨_, List.mem_map_of_mem hp, _, List.mem_map_of_mem hq, ?_⟩
      rw [(met p).mpr h, (failed q).mpr g]
      decide

theorem evaluate_result (lo hi : UInt64) (observation : Option Bool)
    (test : UInt64 → Bool → UInt64) (words : ∀ d b, test d b = 1 ∨ test d b = 2) :
    evaluate lo hi observation test =
      result ((pairs lo hi observation).map fun p => outcome (test p.1 p.2)) := by
  have same : ∀ p : UInt64 × Bool, code (outcome (test p.1 p.2)) = test p.1 p.2 := by
    intro p
    unfold outcome
    rcases words p.1 p.2 with e | e <;> rw [e] <;> rfl
  simp only [evaluate, result, List.foldl_map, same]

/-- The general reduction: for `P` monotone in the distance under each value of the fact and a
test whose word at every whole distance and value of the fact is 1 exactly when `P` holds and 2
exactly when it fails, the host's code satisfies `Reads` for `P` on every interval and observation.
-/
theorem evaluate_exact {test : UInt64 → Bool → UInt64} {P : Rat → Bool → Prop}
    (mono : ∀ b x y, P x b → x ≤ y → P y b)
    (sound : ∀ d b, (test d b = 1 ↔ P (d.toNat : Rat) b) ∧
      (test d b = 2 ↔ ¬ P (d.toNat : Rat) b))
    (lo hi : UInt64) (observation : Option Bool) :
    Reads lo hi observation P (evaluate lo hi observation test) := by
  have words d b : test d b = 1 ∨ test d b = 2 :=
    (Classical.em _).imp (sound d b).1.mpr (sound d b).2.mpr
  have nil : pairs lo hi observation = [] ↔ ¬ ∃ x b, Fits lo hi observation x b := by
    rw [pairs_eq_nil, exists_fits]
  obtain ⟨five, one, two, four, codes⟩ := result_map (pairs lo hi observation)
    (f := fun p => outcome (test p.1 p.2))
    (fun p => (outcome_eq_met _).trans (sound p.1 p.2).1)
    (fun p => (outcome_eq_failed _).trans (not_congr (sound p.1 p.2).1))
  rw [evaluate_result lo hi observation test words]
  refine ⟨five.trans nil, ?_, ?_, ?_, codes⟩
  · rw [one, Ne, nil, Classical.not_not, all_tested mono]
  · rw [two, Ne, nil, Classical.not_not, none_tested mono]
  · rw [four, some_tested mono, some_not_tested mono]

end Demos.ATC.BoundedReadings
