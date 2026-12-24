module

public import Demos.ATC.RadarHistorySpec
public import Demos.ATC.RadarWakeExport

@[expose] public section

/-! The procedure for the establishment fact of `Demos/ATC/RadarHistorySpec.lean`, its proofs, and
the host's calls of the existing exports `distance` and `substitute` of `atcRadarWake.wasm`, with no
new export.

A JavaScript host instantiates the module with no imports, `WebAssembly.instantiate(bytes, {})`,
and passes every word as a `BigInt` in [0, 2^64), which the engine takes modulo 2^64 with all 64
bits kept.  A call with several results returns an array of `BigInt` values, each a small
nonnegative word here.  The host fixes the encounter's words: the clause word, the category words
of the leader and the follower, the fact words of the method and of its authorization, and the
completeness flag, each encoded from a value by the tables of `Demos/ATC/RadarWakeWords.lean`.  It
walks the history oldest first.  For each report, standalone or carried by a liftoff marker, whose
leader aircraft, leader visit, follower aircraft, and follower visit equal the encounter's, compared
as exact 64-bit words (`BigInt` values, never `Number`), it calls
`distance(0n, leader, follower, currency, lo, hi)` with the table word 0 (Table 5-5-1), the two
category words, the report's currency fact word, and its lower and upper bounds, and it keeps the
reply `[outcome, minimum, code]`.  At the first liftoff marker of the follower's aircraft on the
follower's visit it stops after that marker's own report and sets the airborne fact word to 1
(yes); when the walk ends without such a marker, the airborne word is 2 (no), under the external
ground confirmation of the specification's trusted input 3.  It folds the outcome words of the
replies (`foldWords`): 3 (conflict) when one is 4, else 1 (yes) when one is 0, else 2 (no) when the
record is complete and each is 1 or 5, and 0 (unknown) otherwise.  It then calls
`substitute(clause, leader, follower, method, authorized, established, airborne)` with the folded
word as `established`, and it keeps the reply `[overall, clause, cell, method, authorization,
timing, code]`.  Every word that the host encodes from a value is valid, so every reply has code 0;
a reply with another code shows a malformed word, and the host stops instead of folding it.
`host` states this procedure on words, and `host_eq` proves its result.

`series` states these calls on the compiled module for every encounter and history, with the
substitution's overall word 0 exactly under `Positive`.  `Demos/ATC/RadarWakeFile.lean` proves that
the bytes of `build/verified/atcRadarWake.wasm` decode to that module
(`Demos.ATC.RadarWake.atcRadarWake_file_decode`), so `series` describes the module that the file
holds; this module reads no file.  `establishment_rule` states the procedure's combination rule
over the specification's samples, `establishment_eq` relates the procedure to the policy over
realizations, `yes_witness`, `no_witness`, and `unknown_witnesses` give the realizations that
decide each outcome, and `assess_append` keeps the findings when events follow the follower's
liftoff marker. -/

namespace Demos.ATC.RadarHistory

open Wasm LeanExe.Pipeline
open Demos.ATC (WakeClass)
open Demos.ATC.RadarWake

/-! ## The procedure -/

def isLiftoff (f : Ident) : Event → Bool
  | .liftoff who _ => who == f
  | .report _ => false

def reportOf : Event → Option Report
  | .report r => some r
  | .liftoff _ r => r

/-- The report names the encounter's leader and follower with their visits. -/
def pairOf (e : Encounter) (r : Report) : Bool := r.leader == e.leader && r.follower == e.follower

/-- The report of an event when it names the encounter's pair. -/
def pairReport (e : Encounter) (x : Event) : List Report :=
  match reportOf x with
  | some r => if pairOf e r then [r] else []
  | none => []

/-- The samples of the encounter, oldest first, through the first liftoff marker of the follower
on its visit. -/
def samples (e : Encounter) : List Event → List Report
  | [] => []
  | x :: rest => pairReport e x ++ if isLiftoff e.follower x then [] else samples e rest

def lifted (e : Encounter) (h : List Event) : Bool := h.any (isLiftoff e.follower)

/-- The established fact from the distance outcomes of the samples. -/
def combine (complete : Bool) (ds : List Distance) : Fact :=
  if ds.any (· == .inconsistent) then .conflict
  else if ds.any (· == .meets) then .yes
  else if complete && ds.all (fun d => d == .short || d == .none) then .no
  else .unknown

/-- The outcome of the distance test of a sample against Table 5-5-1. -/
def outcome (e : Encounter) (r : Report) : Distance :=
  assessDistance .directlyBehind e.leaderClass e.followerClass r.current r.lo r.hi

def establishment (e : Encounter) (h : List Event) : Fact :=
  combine e.complete ((samples e h).map (outcome e))

def airborne (e : Encounter) (h : List Event) : Fact := if lifted e h then .yes else .no

def assess (e : Encounter) (h : List Event) : Findings :=
  assessSubstitution e.clause e.leaderClass e.followerClass e.method e.authorized
    (establishment e h) (airborne e h)

/-- The host's fold of the outcome words of the `distance` replies into the fact word of the
establishment. -/
def foldWords (complete : Bool) (ws : List UInt64) : UInt64 :=
  if ws.any (· == 4) then 3
  else if ws.any (· == 0) then 1
  else if complete && ws.all (fun w => w == 1 || w == 5) then 2
  else 0

/-! ## Samples -/

theorem liftoff_iff (f : Ident) (x : Event) : isLiftoff f x = true ↔ LiftoffOf f x := by
  cases x <;> simp [isLiftoff, LiftoffOf]

theorem lifted_iff (e : Encounter) (h : List Event) : lifted e h = true ↔ Lifted e h := by
  simp [lifted, Lifted, liftoff_iff]

theorem reportAt_iff (h : List Event) (i : Nat) (r : Report) :
    reportAt h i = some r ↔ ReportAt h i r := by
  unfold reportAt ReportAt
  split <;> simp_all

theorem pair_iff (e : Encounter) (r : Report) :
    pairOf e r = true ↔ r.leader = e.leader ∧ r.follower = e.follower := by
  simp [pairOf]

theorem mem_pairReport (e : Encounter) (x : Event) (r : Report) :
    r ∈ pairReport e x ↔ reportOf x = some r ∧ pairOf e r = true := by
  unfold pairReport
  split
  · rename_i r' k
    rw [k]
    by_cases p : pairOf e r' = true
    · simp only [p, ite_true, List.mem_singleton, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, p⟩
      · rintro ⟨rfl, _⟩; rfl
    · simp only [p, Bool.false_eq_true, ite_false, List.not_mem_nil, Option.some.injEq, false_iff]
      rintro ⟨rfl, q⟩; exact p q
  · rename_i k
    simp [k]

theorem sample_zero (e : Encounter) (x : Event) (rest : List Event) (r : Report) :
    Sample e (x :: rest) 0 r ↔ reportOf x = some r ∧ pairOf e r = true := by
  rw [pair_iff]
  have t : Through e (x :: rest) 0 := fun j hj => absurd hj (Nat.not_lt_zero _)
  have r0 : ReportAt (x :: rest) 0 r ↔ reportOf x = some r := by
    rw [← reportAt_iff]; cases x <;> simp [reportAt, reportOf]
  unfold Sample
  rw [r0]
  exact ⟨fun ⟨a, _, c, d⟩ => ⟨a, c, d⟩, fun ⟨a, c, d⟩ => ⟨a, t, c, d⟩⟩

theorem sample_succ (e : Encounter) (x : Event) (rest : List Event) (j : Nat) (r : Report) :
    Sample e (x :: rest) (j + 1) r ↔ ¬ LiftoffOf e.follower x ∧ Sample e rest j r := by
  unfold Sample
  have hr : ReportAt (x :: rest) (j + 1) r ↔ ReportAt rest j r := by simp [ReportAt]
  have ht : Through e (x :: rest) (j + 1) ↔ ¬ LiftoffOf e.follower x ∧ Through e rest j := by
    constructor
    · intro t
      exact ⟨t 0 (Nat.succ_pos _) x rfl,
        fun k hk y hy => t (k + 1) (by omega) y (by simpa using hy)⟩
    · rintro ⟨n, t⟩ k hk y hy
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy; exact n
      | succ k => exact t k (by omega) y (by simpa using hy)
  rw [hr, ht]
  constructor
  · rintro ⟨a, ⟨b, c⟩, d⟩; exact ⟨b, a, c, d⟩
  · rintro ⟨b, a, c, d⟩; exact ⟨a, ⟨b, c⟩, d⟩

/-- The procedure's samples are the policy's samples. -/
theorem samples_iff (e : Encounter) (h : List Event) (r : Report) :
    r ∈ samples e h ↔ ∃ i, Sample e h i r := by
  induction h with
  | nil => simp [samples, Sample, ReportAt]
  | cons x rest ih =>
    simp only [samples, List.mem_append]
    constructor
    · rintro (m | m)
      · exact ⟨0, (sample_zero e x rest r).mpr ((mem_pairReport e x r).mp m)⟩
      · by_cases l : isLiftoff e.follower x = true
        · simp [l] at m
        · simp only [l, Bool.false_eq_true, ite_false] at m
          obtain ⟨j, s⟩ := ih.mp m
          exact ⟨j + 1, (sample_succ e x rest j r).mpr ⟨fun k => l ((liftoff_iff _ _).mpr k), s⟩⟩
    · rintro ⟨i, s⟩
      cases i with
      | zero => exact Or.inl ((mem_pairReport e x r).mpr ((sample_zero e x rest r).mp s))
      | succ j =>
        obtain ⟨n, s'⟩ := (sample_succ e x rest j r).mp s
        have l : isLiftoff e.follower x = false := by
          cases k : isLiftoff e.follower x
          · rfl
          · exact absurd ((liftoff_iff _ _).mp k) n
        right
        simp only [l, Bool.false_eq_true, ite_false]
        exact ih.mpr ⟨j, s'⟩

theorem sample_report {e : Encounter} {h : List Event} {i : Nat} {r : Report}
    (s : Sample e h i r) : reportAt h i = some r :=
  (reportAt_iff h i r).mpr s.1

/-! ## Outcomes of samples -/

theorem outcome_inconsistent (e : Encounter) (r : Report) :
    outcome e r = .inconsistent ↔
      (∃ m, Table551 e.leaderClass e.followerClass m) ∧ Contradicts r := by
  unfold outcome Contradicts
  rw [distance_inconsistent, reversed_empty]
  rfl

theorem outcome_meets (e : Encounter) (r : Report) :
    outcome e r = .meets ↔
      r.current = .yes ∧ ∃ m, Table551 e.leaderClass e.followerClass m ∧ AllMeet m r.lo r.hi :=
  distance_meets ..

theorem outcome_short (e : Encounter) (r : Report) :
    outcome e r = .short ↔
      r.current = .yes ∧ ∃ m, Table551 e.leaderClass e.followerClass m ∧ AllShort m r.lo r.hi :=
  distance_short ..

theorem outcome_none (e : Encounter) (r : Report) :
    outcome e r = .none ↔ Blank .directlyBehind e.leaderClass e.followerClass :=
  distance_none ..

/-! ## Realizations -/

theorem minimum_pos {l f : WakeClass} {m : Nat} (k : Table551 l f m) : 0 < m := by
  cases l <;> cases f <;> simp [Table551] at k <;> omega

theorem clean_le {r : Report} (k : ¬ Contradicts r) (y : r.current = .yes) : r.lo ≤ r.hi := by
  apply UInt64.not_lt.mp
  intro lt
  exact k (Or.inr ⟨y, (reversed_empty r.lo r.hi).mp lt⟩)

theorem allMeet_iff {m : Nat} {lo hi : UInt64} (o : lo ≤ hi) :
    AllMeet m lo hi ↔ (m : Rat) ≤ (lo.toNat : Rat) := by
  constructor
  · rintro ⟨_, all⟩; exact all _ (within_lo o)
  · intro k; exact ⟨o, fun d ⟨a, _⟩ => Rat.le_trans k a⟩

theorem allShort_iff {m : Nat} {lo hi : UInt64} (o : lo ≤ hi) :
    AllShort m lo hi ↔ (hi.toNat : Rat) < (m : Rat) := by
  constructor
  · rintro ⟨_, all⟩; exact all _ (within_hi o)
  · intro k; exact ⟨o, fun d ⟨_, b⟩ => by grind⟩

theorem low_at {e : Encounter} {h : List Event} {i : Nat} {r : Report} (s : Sample e h i r) :
    low h i = if r.current = .yes then (r.lo.toNat : Rat) else 0 := by
  simp [low, sample_report s]

theorem high_at {e : Encounter} {h : List Event} {i : Nat} {r : Report} (m : Nat)
    (s : Sample e h i r) :
    high h m i = if r.current = .yes then (r.hi.toNat : Rat) else (m : Rat) := by
  simp [high, sample_report s]

/-- Without a contradicting sample, the realization at the lower ends realizes the samples. -/
theorem realizes_low {e : Encounter} {h : List Event}
    (clean : ∀ i r, Sample e h i r → ¬ Contradicts r) : Realizes e h (low h) none := by
  refine ⟨fun i r s => ?_, fun _ => rfl, fun d k => by cases k⟩
  rw [low_at s]
  by_cases y : r.current = .yes
  · simp only [y, ite_true]
    exact ⟨by exact_mod_cast Nat.zero_le _, fun _ => within_lo (clean_le (clean i r s) y)⟩
  · simp only [y, ite_false]
    exact ⟨Rat.le_refl, fun k => absurd k y⟩

/-- Without a contradicting sample, the realization at the upper ends, with a sample at the
minimum when the record is incomplete, realizes the samples. -/
theorem realizes_high {e : Encounter} {h : List Event}
    (clean : ∀ i r, Sample e h i r → ¬ Contradicts r) (m : Nat) :
    Realizes e h (high h m) (missingAt e m) := by
  refine ⟨fun i r s => ?_, fun k => by simp [missingAt, k], fun d k => ?_⟩
  · rw [high_at m s]
    by_cases y : r.current = .yes
    · simp only [y, ite_true]
      exact ⟨by exact_mod_cast Nat.zero_le _, fun _ => within_hi (clean_le (clean i r s) y)⟩
    · simp only [y, ite_false]
      exact ⟨by exact_mod_cast Nat.zero_le _, fun k => absurd k y⟩
  · unfold missingAt at k
    split at k
    · cases k
    · cases k; exact_mod_cast Nat.zero_le _

/-- When the realization at the lower ends reaches the minimum, a current sample's bounds lie at
or above it. -/
theorem low_reaches {e : Encounter} {h : List Event} {m : Nat}
    (clean : ∀ i r, Sample e h i r → ¬ Contradicts r) (pos : 0 < m)
    (est : Establishes e h m (low h) none) :
    ∃ i r, Sample e h i r ∧ r.current = .yes ∧ AllMeet m r.lo r.hi := by
  rcases est with ⟨i, r, s, k⟩ | ⟨d, k, _⟩
  · rw [low_at s] at k
    by_cases y : r.current = .yes
    · simp only [y, ite_true] at k
      exact ⟨i, r, s, y, (allMeet_iff (clean_le (clean i r s) y)).mpr k⟩
    · simp only [y, ite_false] at k
      have : (0 : Rat) < (m : Rat) := by exact_mod_cast pos
      exact absurd k (Rat.not_le.mpr this)
  · cases k

/-- When the realization at the upper ends reaches no minimum, the record is complete and every
sample is current with bounds below the minimum. -/
theorem high_short {e : Encounter} {h : List Event} {m : Nat}
    (clean : ∀ i r, Sample e h i r → ¬ Contradicts r)
    (n : ¬ Establishes e h m (high h m) (missingAt e m)) :
    e.complete = true ∧ ∀ i r, Sample e h i r → r.current = .yes ∧ AllShort m r.lo r.hi := by
  refine ⟨?_, fun i r s => ?_⟩
  · cases c : e.complete
    · exact absurd (Or.inr ⟨m, by simp [missingAt, c], Rat.le_refl⟩) n
    · rfl
  · by_cases y : r.current = .yes
    · refine ⟨y, (allShort_iff (clean_le (clean i r s) y)).mpr ?_⟩
      apply Rat.not_le.mp
      intro k
      exact n (Or.inl ⟨i, r, s, by rw [high_at m s]; simpa [y] using k⟩)
    · exact absurd (Or.inl ⟨i, r, s, by rw [high_at m s]; simp [y]⟩) n

/-- Without a contradicting sample, every realization reaches the minimum exactly when a current
sample's bounds lie at or above it. -/
theorem all_establish {e : Encounter} {h : List Event} {m : Nat}
    (clean : ∀ i r, Sample e h i r → ¬ Contradicts r) (pos : 0 < m) :
    (∀ ρ x, Realizes e h ρ x → Establishes e h m ρ x) ↔
      ∃ i r, Sample e h i r ∧ r.current = .yes ∧ AllMeet m r.lo r.hi := by
  constructor
  · intro all
    exact low_reaches clean pos (all _ _ (realizes_low clean))
  · rintro ⟨i, r, s, y, a⟩ ρ x ⟨fits, _, _⟩
    exact Or.inl ⟨i, r, s, a.2 _ ((fits i r s).2 y)⟩

/-- Without a contradicting sample, no realization reaches the minimum exactly when the record is
complete and every sample is current with bounds below it. -/
theorem none_establish {e : Encounter} {h : List Event} {m : Nat}
    (clean : ∀ i r, Sample e h i r → ¬ Contradicts r) :
    (∀ ρ x, Realizes e h ρ x → ¬ Establishes e h m ρ x) ↔
      e.complete = true ∧ ∀ i r, Sample e h i r → r.current = .yes ∧ AllShort m r.lo r.hi := by
  constructor
  · intro none
    exact high_short clean (none _ _ (realizes_high clean m))
  · rintro ⟨c, all⟩ ρ x ⟨fits, k, _⟩ est
    rcases est with ⟨i, r, s, le⟩ | ⟨d, xd, _⟩
    · obtain ⟨y, a⟩ := all i r s
      exact absurd (a.2 _ ((fits i r s).2 y)) (Rat.not_lt.mpr le)
    · rw [k c] at xd; cases xd

/-! ## The procedure against the policy -/

/-- The first condition of the procedure's rule: the cell is nonempty and a sample contradicts
itself. -/
def Conflicting (e : Encounter) (h : List Event) : Prop :=
  (∃ m, Table551 e.leaderClass e.followerClass m) ∧ ∃ i r, Sample e h i r ∧ Contradicts r

/-- The second condition: a current sample's bounds lie at or above the cell's minimum. -/
def Meeting (e : Encounter) (h : List Event) : Prop :=
  ∃ m, Table551 e.leaderClass e.followerClass m ∧
    ∃ i r, Sample e h i r ∧ r.current = .yes ∧ AllMeet m r.lo r.hi

/-- The third condition: the record is complete, and either the cell is empty or every sample is
current with bounds below the minimum. -/
def Falling (e : Encounter) (h : List Event) : Prop :=
  e.complete = true ∧ (Blank .directlyBehind e.leaderClass e.followerClass ∨
    ∃ m, Table551 e.leaderClass e.followerClass m ∧
      ∀ i r, Sample e h i r → r.current = .yes ∧ AllShort m r.lo r.hi)

theorem mem_outcomes (e : Encounter) (h : List Event) (d : Distance) :
    d ∈ (samples e h).map (outcome e) ↔ ∃ i r, Sample e h i r ∧ outcome e r = d := by
  simp only [List.mem_map, samples_iff]
  constructor
  · rintro ⟨r, ⟨i, s⟩, k⟩; exact ⟨i, r, s, k⟩
  · rintro ⟨i, r, s, k⟩; exact ⟨r, ⟨i, s⟩, k⟩

theorem combine_eq (c : Bool) (ds : List Distance) :
    combine c ds =
      if .inconsistent ∈ ds then .conflict else if .meets ∈ ds then .yes
      else if c = true ∧ ∀ d ∈ ds, d = .short ∨ d = .none then .no else .unknown := by
  have e1 : ds.any (· == .inconsistent) = true ↔ .inconsistent ∈ ds := by simp
  have e2 : ds.any (· == .meets) = true ↔ .meets ∈ ds := by simp
  have e3 : (c && ds.all fun d => d == .short || d == .none) = true ↔
      c = true ∧ ∀ d ∈ ds, d = .short ∨ d = .none := by simp
  unfold combine
  by_cases k1 : .inconsistent ∈ ds
  · rw [ite_eq_left (e1.mpr k1), ite_eq_left k1]
  · rw [ite_eq_right (fun x => k1 (e1.mp x)), ite_eq_right k1]
    by_cases k2 : .meets ∈ ds
    · rw [ite_eq_left (e2.mpr k2), ite_eq_left k2]
    · rw [ite_eq_right (fun x => k2 (e2.mp x)), ite_eq_right k2]
      by_cases k3 : c = true ∧ ∀ d ∈ ds, d = .short ∨ d = .none
      · rw [ite_eq_left (e3.mpr k3), ite_eq_left k3]
      · rw [ite_eq_right (fun x => k3 (e3.mp x)), ite_eq_right k3]

theorem inconsistent_mem (e : Encounter) (h : List Event) :
    .inconsistent ∈ (samples e h).map (outcome e) ↔ Conflicting e h := by
  rw [mem_outcomes, Conflicting]
  constructor
  · rintro ⟨i, r, s, o⟩
    obtain ⟨km, n⟩ := (outcome_inconsistent e r).mp o
    exact ⟨km, i, r, s, n⟩
  · rintro ⟨km, i, r, s, n⟩; exact ⟨i, r, s, (outcome_inconsistent e r).mpr ⟨km, n⟩⟩

theorem meets_mem (e : Encounter) (h : List Event) :
    .meets ∈ (samples e h).map (outcome e) ↔ Meeting e h := by
  rw [mem_outcomes, Meeting]
  constructor
  · rintro ⟨i, r, s, o⟩
    obtain ⟨y, m, km, a⟩ := (outcome_meets e r).mp o
    exact ⟨m, km, i, r, s, y, a⟩
  · rintro ⟨m, km, i, r, s, y, a⟩; exact ⟨i, r, s, (outcome_meets e r).mpr ⟨y, m, km, a⟩⟩

theorem shorts_iff (e : Encounter) (h : List Event) :
    (∀ d ∈ (samples e h).map (outcome e), d = .short ∨ d = .none) ↔
      Blank .directlyBehind e.leaderClass e.followerClass ∨
        ∃ m, Table551 e.leaderClass e.followerClass m ∧
          ∀ i r, Sample e h i r → r.current = .yes ∧ AllShort m r.lo r.hi := by
  have all : (∀ d ∈ (samples e h).map (outcome e), d = .short ∨ d = .none) ↔
      ∀ i r, Sample e h i r → outcome e r = .short ∨ outcome e r = .none := by
    constructor
    · intro k i r s; exact k _ ((mem_outcomes e h _).mpr ⟨i, r, s, rfl⟩)
    · intro k d m; obtain ⟨i, r, s, rfl⟩ := (mem_outcomes e h d).mp m; exact k i r s
  rw [all]
  by_cases b : Blank .directlyBehind e.leaderClass e.followerClass
  · exact ⟨fun _ => Or.inl b, fun _ i r _ => Or.inr ((outcome_none e r).mpr b)⟩
  · obtain ⟨m, km⟩ : ∃ m, Table551 e.leaderClass e.followerClass m :=
      Classical.byContradiction fun n => b fun m k => n ⟨m, k⟩
    constructor
    · intro k
      refine Or.inr ⟨m, km, fun i r s => ?_⟩
      rcases k i r s with o | o
      · obtain ⟨y, n, kn, a⟩ := (outcome_short e r).mp o
        rw [minimum_unique (t := .directlyBehind) kn km] at a
        exact ⟨y, a⟩
      · exact absurd ((outcome_none e r).mp o) b
    · rintro (b' | ⟨n, kn, sh⟩) i r s
      · exact absurd b' b
      · exact Or.inl ((outcome_short e r).mpr ⟨(sh i r s).1, n, kn, (sh i r s).2⟩)

open Classical in
/-- The procedure's rule over the samples: conflict, else yes, else no, else unknown. -/
theorem establishment_rule (e : Encounter) (h : List Event) :
    establishment e h =
      if Conflicting e h then .conflict else if Meeting e h then .yes
      else if Falling e h then .no else .unknown := by
  unfold establishment
  rw [combine_eq]
  have e3 : (e.complete = true ∧
      ∀ d ∈ (samples e h).map (outcome e), d = .short ∨ d = .none) ↔ Falling e h :=
    ⟨fun ⟨a, b⟩ => ⟨a, (shorts_iff e h).mp b⟩, fun ⟨a, b⟩ => ⟨a, (shorts_iff e h).mpr b⟩⟩
  by_cases k1 : Conflicting e h
  · rw [ite_eq_left ((inconsistent_mem e h).mpr k1), ite_eq_left k1]
  · rw [ite_eq_right (fun x => k1 ((inconsistent_mem e h).mp x)), ite_eq_right k1]
    by_cases k2 : Meeting e h
    · rw [ite_eq_left ((meets_mem e h).mpr k2), ite_eq_left k2]
    · rw [ite_eq_right (fun x => k2 ((meets_mem e h).mp x)), ite_eq_right k2]
      by_cases k3 : Falling e h
      · rw [ite_eq_left (e3.mpr k3), ite_eq_left k3]
      · rw [ite_eq_right (fun x => k3 (e3.mp x)), ite_eq_right k3]

/-- The procedure computes the policy's established fact for every encounter and history. -/
theorem establishment_eq (e : Encounter) (h : List Event) :
    establishment e h = Established e h := by
  rw [establishment_rule]
  unfold Established
  by_cases b : Blank .directlyBehind e.leaderClass e.followerClass
  · have nk : ¬ ∃ m, Table551 e.leaderClass e.followerClass m := fun ⟨m, k⟩ => b m k
    rw [ite_eq_right (fun (k : Conflicting e h) => nk k.1),
      ite_eq_right (fun ⟨m, k, _⟩ => nk ⟨m, k⟩ : ¬ Meeting e h), ite_eq_left b]
    by_cases cp : e.complete = true
    · rw [ite_eq_left (show Falling e h from ⟨cp, Or.inl b⟩), ite_eq_left cp]
    · rw [ite_eq_right (fun k : Falling e h => cp k.1), ite_eq_right cp]
  · obtain ⟨m, km⟩ : ∃ m, Table551 e.leaderClass e.followerClass m :=
      Classical.byContradiction fun n => b fun m k => n ⟨m, k⟩
    have pos := minimum_pos km
    have uniq : ∀ n, Table551 e.leaderClass e.followerClass n → n = m :=
      fun n kn => minimum_unique (t := .directlyBehind) kn km
    rw [ite_eq_right b]
    by_cases c : ∃ i r, Sample e h i r ∧ Contradicts r
    · rw [ite_eq_left (show Conflicting e h from ⟨⟨m, km⟩, c⟩), ite_eq_left c]
    · have clean : ∀ i r, Sample e h i r → ¬ Contradicts r := fun i r s k => c ⟨i, r, s, k⟩
      rw [ite_eq_right (fun (k : Conflicting e h) => c k.2), ite_eq_right c]
      have yes : (∀ n, Table551 e.leaderClass e.followerClass n →
          ∀ ρ x, Realizes e h ρ x → Establishes e h n ρ x) ↔ Meeting e h := by
        constructor
        · intro all; exact ⟨m, km, (all_establish clean pos).mp (all m km)⟩
        · rintro ⟨n, kn, p⟩ n' kn'
          rw [uniq n' kn']; rw [uniq n kn] at p
          exact (all_establish clean pos).mpr p
      have no : (∀ n, Table551 e.leaderClass e.followerClass n →
          ∀ ρ x, Realizes e h ρ x → ¬ Establishes e h n ρ x) ↔ Falling e h := by
        constructor
        · intro all
          obtain ⟨cp, sh⟩ := (none_establish clean).mp (all m km)
          exact ⟨cp, Or.inr ⟨m, km, sh⟩⟩
        · rintro ⟨cp, b' | ⟨n, kn, sh⟩⟩ n' kn'
          · exact absurd b' b
          · rw [uniq n' kn']; rw [uniq n kn] at sh
            exact (none_establish clean).mpr ⟨cp, sh⟩
      by_cases y : Meeting e h
      · rw [ite_eq_left y, ite_eq_left (yes.mpr y)]
      · rw [ite_eq_right y, ite_eq_right (fun k => y (yes.mp k))]
        by_cases z : Falling e h
        · rw [ite_eq_left z, ite_eq_left (no.mpr z)]
        · rw [ite_eq_right z, ite_eq_right (fun k => z (no.mp k))]

theorem airborne_eq (e : Encounter) (h : List Event) : airborne e h = Airborne e h := by
  unfold airborne Airborne
  by_cases k : Lifted e h
  · simp [k, (lifted_iff e h).mpr k]
  · have : lifted e h = false := by
      cases c : lifted e h
      · rfl
      · exact absurd ((lifted_iff e h).mp c) k
    simp [k, this]

/-- The findings are those of `assessSubstitution` with the policy's established and airborne
facts, so every theorem of `Demos/ATC/RadarWakeProof.lean` and `substitute_meaning` applies. -/
theorem assess_eq (e : Encounter) (h : List Event) :
    assess e h = assessSubstitution e.clause e.leaderClass e.followerClass e.method e.authorized
      (Established e h) (Airborne e h) := by
  rw [assess, establishment_eq, airborne_eq]

/-! ## Each established fact -/

/-- Yes: the cell is nonempty, no sample contradicts itself, and a current sample's bounds lie at
or above the minimum. -/
theorem established_yes (e : Encounter) (h : List Event) :
    Established e h = .yes ↔ ∃ m, Table551 e.leaderClass e.followerClass m ∧
      (∀ i r, Sample e h i r → ¬ Contradicts r) ∧
      ∃ i r, Sample e h i r ∧ r.current = .yes ∧ AllMeet m r.lo r.hi := by
  rw [← establishment_eq, establishment_rule]
  by_cases c1 : Conflicting e h
  · rw [ite_eq_left c1]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, _, clean, _⟩
    obtain ⟨_, i, r, s, n⟩ := c1
    exact clean i r s n
  · rw [ite_eq_right c1]
    by_cases c2 : Meeting e h
    · rw [ite_eq_left c2]
      obtain ⟨m, km, p⟩ := c2
      exact ⟨fun _ => ⟨m, km, fun i r s n => c1 ⟨⟨m, km⟩, i, r, s, n⟩, p⟩, fun _ => rfl⟩
    · rw [ite_eq_right c2]
      have n : ¬ ∃ m, Table551 e.leaderClass e.followerClass m ∧
          (∀ i r, Sample e h i r → ¬ Contradicts r) ∧
          ∃ i r, Sample e h i r ∧ r.current = .yes ∧ AllMeet m r.lo r.hi :=
        fun ⟨m, km, _, p⟩ => c2 ⟨m, km, p⟩
      split <;> simp [n]

/-- No: the record is complete, and either the cell is empty or every sample is current with
bounds below the minimum. -/
theorem established_no (e : Encounter) (h : List Event) :
    Established e h = .no ↔ e.complete = true ∧
      (Blank .directlyBehind e.leaderClass e.followerClass ∨
        ∃ m, Table551 e.leaderClass e.followerClass m ∧
          ∀ i r, Sample e h i r → r.current = .yes ∧ AllShort m r.lo r.hi) := by
  rw [← establishment_eq, establishment_rule]
  show _ ↔ Falling e h
  by_cases c3 : Falling e h
  · have n1 : ¬ Conflicting e h := by
      rintro ⟨⟨m, km⟩, i, r, s, n⟩
      rcases c3.2 with b | ⟨n', kn, sh⟩
      · exact b m km
      · obtain ⟨y, a⟩ := sh i r s
        rcases n with n | ⟨_, n⟩
        · rw [y] at n; cases n
        · exact n _ (within_lo a.1)
    have n2 : ¬ Meeting e h := by
      rintro ⟨m, km, i, r, s, _, a⟩
      rcases c3.2 with b | ⟨n', kn, sh⟩
      · exact b m km
      · rw [minimum_unique (t := .directlyBehind) kn km] at sh
        exact Rat.not_lt.mpr (a.2 _ (within_lo a.1)) ((sh i r s).2.2 _ (within_lo a.1))
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left c3]
    exact ⟨fun _ => c3, fun _ => rfl⟩
  · refine ⟨fun k => ?_, fun k => absurd k c3⟩
    split at k <;> (try split at k) <;> cases k

/-- Conflict: the cell is nonempty and a sample contradicts itself. -/
theorem established_conflict (e : Encounter) (h : List Event) :
    Established e h = .conflict ↔ (∃ m, Table551 e.leaderClass e.followerClass m) ∧
      ∃ i r, Sample e h i r ∧ Contradicts r := by
  rw [← establishment_eq, establishment_rule]
  show _ ↔ Conflicting e h
  by_cases c1 : Conflicting e h
  · rw [ite_eq_left c1]; exact ⟨fun _ => c1, fun _ => rfl⟩
  · rw [ite_eq_right c1]
    refine ⟨fun k => ?_, fun k => absurd k c1⟩
    split at k <;> (try split at k) <;> cases k

/-- Without a contradicting sample, the realization at the lower ends realizes the samples, so the
quantifiers of `Established` range over a nonempty set of realizations. -/
theorem realizable (e : Encounter) (h : List Event)
    (clean : ∀ i r, Sample e h i r → ¬ Contradicts r) : ∃ ρ x, Realizes e h ρ x :=
  ⟨_, _, realizes_low clean⟩

/-- A positive result has a realization: the one at the lower ends reaches the minimum. -/
theorem yes_witness {e : Encounter} {h : List Event} {m : Nat}
    (km : Table551 e.leaderClass e.followerClass m) (k : Established e h = .yes) :
    Realizes e h (low h) none ∧ Establishes e h m (low h) none := by
  obtain ⟨n, kn, clean, i, r, s, y, a⟩ := (established_yes e h).mp k
  rw [minimum_unique (t := .directlyBehind) kn km] at a
  refine ⟨realizes_low clean, Or.inl ⟨i, r, s, ?_⟩⟩
  rw [low_at s]
  simpa [y] using (allMeet_iff (clean_le (clean i r s) y)).mp a

/-- A negative result on a nonempty cell: the realization at the upper ends realizes the samples
and reaches no minimum. -/
theorem no_witness {e : Encounter} {h : List Event} {m : Nat}
    (km : Table551 e.leaderClass e.followerClass m) (k : Established e h = .no) :
    Realizes e h (high h m) (missingAt e m) ∧ ¬ Establishes e h m (high h m) (missingAt e m) := by
  have b : ¬ Blank .directlyBehind e.leaderClass e.followerClass := fun b => b m km
  obtain ⟨cp, b' | ⟨n, kn, sh⟩⟩ := (established_no e h).mp k
  · exact absurd b' b
  · rw [minimum_unique (t := .directlyBehind) kn km] at sh
    have clean : ∀ i r, Sample e h i r → ¬ Contradicts r := by
      intro i r s n
      rcases n with n | ⟨_, n⟩
      · rw [(sh i r s).1] at n; cases n
      · exact n _ (within_lo (sh i r s).2.1)
    exact ⟨realizes_high clean m,
      (none_establish clean).mpr ⟨cp, sh⟩ _ _ (realizes_high clean m)⟩

/-- An unknown result on a nonempty cell: the realization at the lower ends realizes the samples
and reaches no minimum, and the realization at the upper ends, with a sample at the minimum when
the record is incomplete, realizes them and reaches it. -/
theorem unknown_witnesses {e : Encounter} {h : List Event} {m : Nat}
    (km : Table551 e.leaderClass e.followerClass m) (k : Established e h = .unknown) :
    Realizes e h (low h) none ∧ ¬ Establishes e h m (low h) none ∧
      Realizes e h (high h m) (missingAt e m) ∧ Establishes e h m (high h m) (missingAt e m) := by
  have pos := minimum_pos km
  have clean : ∀ i r, Sample e h i r → ¬ Contradicts r := by
    intro i r s n
    have := (established_conflict e h).mpr ⟨⟨m, km⟩, i, r, s, n⟩
    rw [k] at this; cases this
  have nyes : ¬ ∃ i r, Sample e h i r ∧ r.current = .yes ∧ AllMeet m r.lo r.hi := by
    intro p
    have := (established_yes e h).mpr ⟨m, km, clean, p⟩
    rw [k] at this; cases this
  have nno : ¬ (e.complete = true ∧ ∀ i r, Sample e h i r → r.current = .yes ∧
      AllShort m r.lo r.hi) := by
    intro ⟨cp, sh⟩
    have := (established_no e h).mpr ⟨cp, Or.inr ⟨m, km, sh⟩⟩
    rw [k] at this; cases this
  exact ⟨realizes_low clean, fun est => nyes (low_reaches clean pos est), realizes_high clean m,
    Classical.byContradiction fun n => nno (high_short clean n)⟩

/-! ## Later history -/

theorem samples_append (e : Encounter) {h : List Event} (k : Lifted e h) (later : List Event) :
    samples e (h ++ later) = samples e h := by
  induction h with
  | nil => obtain ⟨x, m, _⟩ := k; cases m
  | cons x rest ih =>
    simp only [List.cons_append, samples]
    by_cases l : isLiftoff e.follower x = true
    · simp only [l, ite_true]
    · obtain ⟨y, m, ly⟩ := k
      have k' : Lifted e rest := by
        rcases List.mem_cons.mp m with rfl | m
        · exact absurd ((liftoff_iff _ _).mpr ly) l
        · exact ⟨y, m, ly⟩
      simp only [l, Bool.false_eq_true, ite_false, ih k']

theorem lifted_append (e : Encounter) {h : List Event} (k : Lifted e h) (later : List Event) :
    lifted e (h ++ later) = lifted e h := by
  have k' := (lifted_iff e h).mpr k
  unfold lifted at k' ⊢
  rw [List.any_append, k', Bool.true_or]

/-- After the follower's liftoff marker, later events change neither the established fact nor the
airborne fact, so the findings stay the same for the same encounter and completeness flag. -/
theorem assess_append (e : Encounter) {h : List Event} (k : Lifted e h) (later : List Event) :
    assess e (h ++ later) = assess e h := by
  unfold assess establishment airborne
  rw [samples_append e k, lifted_append e k]

theorem established_append (e : Encounter) {h : List Event} (k : Lifted e h)
    (later : List Event) : Established e (h ++ later) = Established e h := by
  rw [← establishment_eq, ← establishment_eq]
  unfold establishment
  rw [samples_append e k]

/-! ## The timing finding -/

/-- The timing finding from the history: met when established, failed when the follower lifted off
without establishment, pending while it has not lifted off, and unknown or inconsistent with the
established fact. -/
theorem timing_history (e : Encounter) (h : List Event) :
    ((assess e h).timing = .met ↔ Established e h = .yes) ∧
      ((assess e h).timing = .failed ↔ Established e h = .no ∧ Lifted e h) ∧
      ((assess e h).timing = .pending ↔ Established e h = .no ∧ ¬ Lifted e h) ∧
      ((assess e h).timing = .unknown ↔ Established e h = .unknown) ∧
      ((assess e h).timing = .inconsistent ↔ Established e h = .conflict) := by
  rw [assess_eq]
  simp only [assessSubstitution]
  unfold Airborne
  generalize Established e h = x
  by_cases l : Lifted e h <;> cases x <;> simp [l, timingGrade]

/-! ## The host's calls -/

theorem foldWords_words (c : Bool) (ds : List Distance) :
    foldWords c (ds.map distanceWord) = factWord (combine c ds) := by
  have e1 : (ds.map distanceWord).any (· == 4) = ds.any (· == .inconsistent) := by
    rw [List.any_map]; congr 1; funext d; cases d <;> decide
  have e2 : (ds.map distanceWord).any (· == 0) = ds.any (· == .meets) := by
    rw [List.any_map]; congr 1; funext d; cases d <;> decide
  have e3 : (ds.map distanceWord).all (fun w => w == 1 || w == 5) =
      ds.all (fun d => d == .short || d == .none) := by
    rw [List.all_map]; congr 1; funext d; cases d <;> decide
  unfold foldWords combine
  rw [e1, e2, e3]
  cases ds.any (· == .inconsistent) <;> cases ds.any (· == .meets) <;>
    cases (c && ds.all fun d => d == .short || d == .none) <;> rfl

/-- The substitution's overall word is 0 exactly under `Positive`. -/
theorem positive_iff (e : Encounter) (h : List Event) :
    (encodeFindings (assess e h)).overall = 0 ↔ Positive e h := by
  rw [show (0 : UInt64) = gradeWord .met from rfl]
  simp only [encodeFindings]
  rw [gradeWord_inj, assess_eq, substitution_met, established_yes]
  unfold Positive
  constructor
  · rintro ⟨sc, _, my, ay, m, km, clean, ex⟩; exact ⟨sc, my, ay, m, km, clean, ex⟩
  · rintro ⟨sc, my, ay, m, km, clean, ex⟩; exact ⟨sc, ⟨m, km⟩, my, ay, m, km, clean, ex⟩

/-- The host's calls for the encounter `e` after the history `h`: for each sample, the `distance`
call with Table 5-5-1 returns the outcome word of the sample, the cell's minimum, and code 0, and
the `substitute` call with the host's fold of those outcome words and the airborne fact word
returns the findings words of `assess` and code 0.  The fold reads the outcome words as a set, so
the order and repetition of the calls do not change it. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (e : Encounter)
    (h : List Event) : Prop :=
  (∀ r ∈ samples e h, Measured mod env store (tableWord .directlyBehind)
    (categoryWord e.leaderClass) (categoryWord e.followerClass) (factWord r.current) r.lo r.hi
    (distanceWord (outcome e r), tableCell .directlyBehind e.leaderClass e.followerClass, 0)) ∧
  Substituted mod env store (clauseWord e.clause) (categoryWord e.leaderClass)
    (categoryWord e.followerClass) (factWord e.method) (factWord e.authorized)
    (foldWords e.complete ((samples e h).map fun r => distanceWord (outcome e r)))
    (factWord (airborne e h)) (encodeFindings (assess e h), 0)

/-- For every encounter and history, the host's calls return the procedure's words, and the
substitution's overall word is 0 exactly under `Positive`. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (e : Encounter) (h : List Event),
    Calls mod env store e h ∧ ((encodeFindings (assess e h)).overall = 0 ↔ Positive e h)

theorem series : Series compiled.module := fun env store e h => by
  refine ⟨⟨fun r _ => ?_, ?_⟩, positive_iff e h⟩
  · have u := distanceCall env store (tableWord .directlyBehind) (categoryWord e.leaderClass)
      (categoryWord e.followerClass) (factWord r.current) r.lo r.hi
    rw [distance_values] at u
    exact u
  · have u := substituteCall env store (clauseWord e.clause) (categoryWord e.leaderClass)
      (categoryWord e.followerClass) (factWord e.method) (factWord e.authorized)
      (factWord (establishment e h)) (factWord (airborne e h))
    rw [substitute_values] at u
    have m : (samples e h).map (fun r => distanceWord (outcome e r)) =
        ((samples e h).map (outcome e)).map distanceWord := by rw [List.map_map]; rfl
    rw [m, foldWords_words]
    exact u

/-- The host's procedure on words: the `distance` calls of the samples, the fold of their outcome
words, the airborne word, and the `substitute` call. -/
def host (e : Encounter) (h : List Event) : FindingsWords × UInt64 :=
  substitute (clauseWord e.clause) (categoryWord e.leaderClass) (categoryWord e.followerClass)
    (factWord e.method) (factWord e.authorized)
    (foldWords e.complete ((samples e h).map fun r =>
      (distance (tableWord .directlyBehind) (categoryWord e.leaderClass)
        (categoryWord e.followerClass) (factWord r.current) r.lo r.hi).1))
    (if lifted e h then 1 else 2)

theorem host_eq (e : Encounter) (h : List Event) : host e h = (encodeFindings (assess e h), 0) := by
  unfold host
  simp only [distance_values]
  have m : (samples e h).map (fun r => distanceWord (outcome e r)) =
      ((samples e h).map (outcome e)).map distanceWord := by rw [List.map_map]; rfl
  have a : (if lifted e h then (1 : UInt64) else 2) = factWord (airborne e h) := by
    unfold airborne; cases lifted e h <;> rfl
  rw [show (fun r : Report => distanceWord (assessDistance .directlyBehind e.leaderClass
    e.followerClass r.current r.lo r.hi)) = fun r => distanceWord (outcome e r) from rfl, m,
    foldWords_words, a, substitute_values]
  rfl

end Demos.ATC.RadarHistory
