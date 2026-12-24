module

public import Demos.ATC.Model

@[expose] public section

/-! The time method for two full-length, same-direction departures using
one runway. This tests only the specified wake interval. No category pair
falls through to an implicit zero-second interval. -/

namespace Demos.ATC

/-- Wake categories A through I, distinct from same-runway separation
categories I, II and III. -/
inductive WakeClass where
  | A | B | C | D | E | F | G | H | I
  deriving DecidableEq, Repr

/-- JO 7110.65BB Change 3, 3-9-6(f)(1–3) and (g)(1), restricted to the
same runway. Times are seconds. The four disjuncts follow the paragraphs. -/
def FAA.WakeInterval (lead following : WakeClass) (seconds : Nat) : Prop :=
  (lead = .A ∧ following ∈ [.B, .C, .D, .E, .F, .G, .H, .I] ∧ seconds = 180) ∨
  (lead ∈ [.B, .D] ∧ following ∈ [.B, .C, .D, .E, .F, .G, .H, .I] ∧ seconds = 120) ∨
  (lead = .C ∧ following ∈ [.E, .F, .G, .H, .I] ∧ seconds = 120) ∨
  (lead = .E ∧ following = .I ∧ seconds = 120)

namespace Wake

def interval (lead following : WakeClass) : Option Nat :=
  match lead, following with
  | _, .A => none
  | .A, _ => some 180
  | .B, _ | .D, _ => some 120
  | .C, .B | .C, .C | .C, .D => none
  | .C, _ | .E, .I => some 120
  | _, _ => none

/-- All 81 ordered category pairs and arbitrary candidate intervals. -/
theorem interval_iff (lead following : WakeClass) (seconds : Nat) :
    interval lead following = some seconds ↔ FAA.WakeInterval lead following seconds := by
  cases lead <;> cases following <;> simp [FAA.WakeInterval, interval, eq_comm]

structure Window where
  earliest : Rat
  latest : Rat
  deriving Repr

def Window.Contains (w : Window) (t : Rat) : Prop := w.earliest ≤ t ∧ t ≤ w.latest

/-- The host binds the lead's actual roll start (not its clearance time),
the two categories, the procedure and clock bounds to the operations. -/
structure Pair where
  lead : Departure
  following : Departure
  leadClass : WakeClass
  followingClass : WakeClass
  sameDirectionFullLength : Bool
  timeMethod : Bool
  rollStart : Window
  now : Window
  deriving Repr

def Pair.Valid (q : Pair) : Prop :=
  q.lead.runway = q.following.runway ∧ q.lead.operation ≠ q.following.operation ∧
  q.lead.aircraft ≠ q.following.aircraft ∧ q.sameDirectionFullLength = true ∧
  q.timeMethod = true ∧ q.rollStart.earliest ≤ q.rollStart.latest ∧
  q.now.earliest ≤ q.now.latest ∧ q.rollStart.latest ≤ q.now.earliest

instance (q : Pair) : Decidable q.Valid := by
  unfold Pair.Valid
  infer_instance

inductive Result where
  | refer
  | holdUntil (time : Rat)
  | intervalMet
  deriving DecidableEq, Repr

/-- Conservative scheduling policy for the issuance recommendation following
3-9-6(e). Use the latest possible start and earliest possible current time. -/
def assess (q : Pair) : Result :=
  if q.Valid then
    match interval q.leadClass q.followingClass with
    | none => .refer
    | some n =>
      let deadline := q.rollStart.latest + (n : Rat)
      if deadline ≤ q.now.earliest then .intervalMet else .holdUntil deadline
  else .refer

def Elapsed (q : Pair) (n : Nat) : Prop :=
  ∀ start now, q.rollStart.Contains start → q.now.Contains now → start + (n : Rat) ≤ now

theorem elapsed_iff {q : Pair} (v : q.Valid) (n : Nat) :
    Elapsed q n ↔ q.rollStart.latest + (n : Rat) ≤ q.now.earliest := by
  obtain ⟨_, _, _, _, _, hs, hn, _⟩ := v
  constructor
  · intro all
    exact all _ _ ⟨hs, Rat.le_refl⟩ ⟨Rat.le_refl, hn⟩
  · rintro enough start now ⟨_, ls⟩ ⟨en, _⟩
    grind

theorem assess_iff (q : Pair) :
    assess q = .intervalMet ↔ q.Valid ∧
      ∃ n, FAA.WakeInterval q.leadClass q.followingClass n ∧ Elapsed q n := by
  unfold assess
  split
  · rename_i v
    cases e : interval q.leadClass q.followingClass <;>
      simp [v, ← interval_iff, e, elapsed_iff v]
  · rename_i invalid
    simp [invalid]

/-- The reported deadline is sufficient for all admitted starts and is the
least such upper bound. The latest start witnesses failure at any earlier time. -/
theorem hold_exact {q : Pair} {t : Rat} (h : assess q = .holdUntil t) :
    q.Valid ∧ q.now.earliest < t ∧
    ∃ n, FAA.WakeInterval q.leadClass q.followingClass n ∧
      ∀ candidate : Rat, t ≤ candidate ↔
        ∀ start, q.rollStart.Contains start → start + (n : Rat) ≤ candidate := by
  unfold assess at h
  split at h
  · rename_i v
    cases e : interval q.leadClass q.followingClass with
    | none => simp [e] at h
    | some n =>
      simp only [e] at h
      split at h
      · contradiction
      · rename_i short
        cases h
        refine ⟨v, by grind, n, (interval_iff _ _ _).mp e, fun candidate => ?_⟩
        constructor
        · rintro enough start ⟨_, ls⟩
          grind
        · intro all
          exact all _ ⟨v.2.2.2.2.2.1, Rat.le_refl⟩
  · contradiction

end Wake
end Demos.ATC
