module

public import Demos.ATC.RadarHistory

@[expose] public section

/-! The evidence for liftoff consists of the follower's marker for its visit in the history and
an explicit assertion that the follower remained on the ground through the check.  The assertion
replaces the third trusted input of `RadarHistorySpec`.  Its absence leaves the aircraft's
position open unless the history contains the marker.

The host obtains a distance result at each selected observation.  At the check it uses those
results in `substitute` only when exactly one source supplies timing evidence.  Without either
source it passes two unknown facts.  With both sources it passes two conflicts.  In all cases
the remaining inputs come from the selected encounter. -/

namespace Demos.ATC.RadarHistory.Evidence

open Demos.ATC.RadarWake
open Demos.ATC.RadarHistory

/-! ## The policy -/

/-- Exactly one source of timing evidence: the follower's marker for its visit without a ground
assertion, or a ground assertion without that marker. -/
def OneSource (e : Encounter) (h : List Event) (grounded : Bool) : Prop :=
  (Lifted e h ∧ grounded = false) ∨ (¬ Lifted e h ∧ grounded = true)

open Classical in
/-- The established and airborne facts of the policy: those of `Demos/ATC/RadarHistorySpec.lean`
with one source, unknown and unknown with none, and conflict and conflict with both. -/
noncomputable def timingFacts (e : Encounter) (h : List Event) (grounded : Bool) : Fact × Fact :=
  if Lifted e h then
    (if grounded then (.conflict, .conflict) else (Established e h, .yes))
  else
    (if grounded then (Established e h, .no) else (.unknown, .unknown))

noncomputable def Policy (e : Encounter) (h : List Event) (grounded : Bool) : Findings :=
  assessSubstitution e.clause e.leaderClass e.followerClass e.method e.authorized
    (timingFacts e h grounded).1 (timingFacts e h grounded).2

/-! ## The host's procedure on words -/

/-- The established and airborne words that the host passes to `substitute`. -/
def timingWords (e : Encounter) (h : List Event) (grounded : Bool) : UInt64 × UInt64 :=
  if lifted e h != grounded then
    (foldWords e.complete ((samples e h).map fun r =>
      (distance (tableWord .directlyBehind) (categoryWord e.leaderClass)
        (categoryWord e.followerClass) (factWord r.current) r.lo r.hi).1),
      if lifted e h then 1 else 2)
  else
    let w := factWord (if grounded then .conflict else .unknown)
    (w, w)

def guarded (e : Encounter) (h : List Event) (grounded : Bool) : FindingsWords × UInt64 :=
  if lifted e h != grounded then host e h
  else
    let w := factWord (if grounded then .conflict else .unknown)
    substitute (clauseWord e.clause) (categoryWord e.leaderClass) (categoryWord e.followerClass)
      (factWord e.method) (factWord e.authorized) w w

/-! ## The procedure against the policy -/

theorem one_source_iff (e : Encounter) (h : List Event) (grounded : Bool) :
    (lifted e h != grounded) = true ↔ OneSource e h grounded := by
  unfold OneSource
  rw [← lifted_iff]
  cases lifted e h <;> cases grounded <;> simp

theorem guarded_words (e : Encounter) (h : List Event) (grounded : Bool) :
    guarded e h grounded =
      substitute (clauseWord e.clause) (categoryWord e.leaderClass)
        (categoryWord e.followerClass) (factWord e.method) (factWord e.authorized)
        (timingWords e h grounded).1 (timingWords e h grounded).2 := by
  unfold guarded timingWords host
  split <;> rfl

/-- With one source the policy's findings are those of `Demos.ATC.RadarHistory.assess`. -/
theorem policy_one_source {e : Encounter} {h : List Event} {grounded : Bool}
    (k : OneSource e h grounded) : Policy e h grounded = assess e h := by
  rw [assess_eq]
  unfold Policy timingFacts Airborne
  rcases k with ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> simp [l]

theorem guarded_eq (e : Encounter) (h : List Event) (grounded : Bool) :
    guarded e h grounded = (encodeFindings (Policy e h grounded), 0) := by
  by_cases k : OneSource e h grounded
  · rw [policy_one_source k, ← host_eq]
    unfold guarded
    rw [ite_eq_left ((one_source_iff e h grounded).mpr k)]
  · have n : (lifted e h != grounded) = false := by
      cases c : (lifted e h != grounded)
      · rfl
      · exact absurd ((one_source_iff e h grounded).mp c) k
    have l : Lifted e h ↔ grounded = true := by
      unfold OneSource at k
      cases grounded <;> simp_all
    unfold guarded Policy timingFacts
    rw [n]
    cases grounded
    · have nl : ¬ Lifted e h := fun x => by simpa using l.mp x
      simp only [nl, Bool.false_eq_true, ite_false, substitute_values]
    · simp only [l.mpr rfl, Bool.false_eq_true, ite_true, ite_false, substitute_values]

/-- The words that the host passes to `substitute` are the fact words of the policy's established
and airborne facts in every state. -/
theorem timingWords_facts (e : Encounter) (h : List Event) (grounded : Bool) :
    timingWords e h grounded =
      (factWord (timingFacts e h grounded).1, factWord (timingFacts e h grounded).2) := by
  have est : foldWords e.complete ((samples e h).map fun r =>
      (distance (tableWord .directlyBehind) (categoryWord e.leaderClass)
        (categoryWord e.followerClass) (factWord r.current) r.lo r.hi).1) =
      factWord (Established e h) := by
    simp only [distance_values]
    have m : (samples e h).map (fun r => distanceWord (outcome e r)) =
        ((samples e h).map (outcome e)).map distanceWord := by rw [List.map_map]; rfl
    rw [show (fun r : Report => distanceWord (assessDistance .directlyBehind e.leaderClass
      e.followerClass r.current r.lo r.hi)) = fun r => distanceWord (outcome e r) from rfl, m,
      foldWords_words, ← establishment_eq]
    rfl
  unfold timingWords timingFacts
  by_cases l : Lifted e h
  · have b := (lifted_iff e h).mpr l
    cases grounded <;>
      simp only [b, l, est, bne_self_eq_false, Bool.bne_false, Bool.false_eq_true, ite_true,
        ite_false]
    rfl
  · have b : lifted e h = false := by
      cases c : lifted e h
      · rfl
      · exact absurd ((lifted_iff e h).mp c) l
    cases grounded <;>
      simp only [b, l, est, bne_self_eq_false, Bool.bne_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false]
    rfl

/-! ## The findings -/

/-- The clause, cell, method, and authorization findings do not depend on the timing evidence. -/
theorem policy_findings (e : Encounter) (h : List Event) (grounded : Bool) :
    (Policy e h grounded).clause = (assess e h).clause ∧
      (Policy e h grounded).cell = (assess e h).cell ∧
      (Policy e h grounded).method = (assess e h).method ∧
      (Policy e h grounded).authorization = (assess e h).authorization :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The overall finding is met exactly under the earlier positive condition and exactly one
source of timing evidence. -/
theorem policy_positive (e : Encounter) (h : List Event) (grounded : Bool) :
    (encodeFindings (Policy e h grounded)).overall = 0 ↔
      Positive e h ∧ OneSource e h grounded := by
  by_cases k : OneSource e h grounded
  · rw [policy_one_source k, positive_iff]
    exact ⟨fun p => ⟨p, k⟩, fun p => p.1⟩
  · rw [show (0 : UInt64) = gradeWord .met from rfl]
    simp only [encodeFindings, gradeWord_inj, Policy, substitution_met]
    have : (timingFacts e h grounded).1 ≠ .yes := by
      unfold timingFacts OneSource at *
      by_cases l : Lifted e h <;> cases grounded <;> simp_all
    exact ⟨fun p => absurd p.2.2.2.2 this, fun p => absurd p.2 k⟩

/-- The timing finding: unknown with no source and inconsistent with both, whatever the overall
finding, and that of `Demos.ATC.RadarHistory.assess` with one source. -/
theorem policy_timing (e : Encounter) (h : List Event) (grounded : Bool) :
    (¬ Lifted e h → grounded = false → (Policy e h grounded).timing = .unknown) ∧
      (Lifted e h → grounded = true → (Policy e h grounded).timing = .inconsistent) ∧
      (OneSource e h grounded → (Policy e h grounded).timing = (assess e h).timing) := by
  refine ⟨fun l g => ?_, fun l g => ?_, fun k => by rw [policy_one_source k]⟩
  · simp [Policy, timingFacts, l, g, assessSubstitution, timingGrade]
  · simp [Policy, timingFacts, l, g, assessSubstitution, timingGrade]

/-! ## The module's replies -/

/-- Every selected report has its own distance result, including reports before a check
with missing or conflicting timing evidence.  The last call uses the policy's two fact words. -/
def Calls (mod : Wasm.Module) (env : Wasm.HostEnv Unit) (store : Wasm.Store Unit) (e : Encounter)
    (h : List Event) (grounded : Bool) : Prop :=
  (∀ r ∈ samples e h, Measured mod env store (tableWord .directlyBehind)
    (categoryWord e.leaderClass) (categoryWord e.followerClass) (factWord r.current) r.lo r.hi
    (distanceWord (outcome e r), tableCell .directlyBehind e.leaderClass e.followerClass, 0)) ∧
  timingWords e h grounded =
    (factWord (timingFacts e h grounded).1, factWord (timingFacts e h grounded).2) ∧
  Substituted mod env store (clauseWord e.clause) (categoryWord e.leaderClass)
    (categoryWord e.followerClass) (factWord e.method) (factWord e.authorized)
    (timingWords e h grounded).1 (timingWords e h grounded).2
    (encodeFindings (Policy e h grounded), 0)

/-- For every encounter, history, and ground assertion, the host's calls return the policy's
words, and the overall word is 0 exactly under `Positive` and one source. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : Wasm.HostEnv Unit) (store : Wasm.Store Unit) (e : Encounter) (h : List Event)
    (grounded : Bool), Calls mod env store e h grounded ∧
      ((encodeFindings (Policy e h grounded)).overall = 0 ↔ Positive e h ∧ OneSource e h grounded)

theorem series : Series compiled.module := fun env store e h grounded => by
  refine ⟨⟨(RadarHistory.series env store e h).1.1, timingWords_facts e h grounded, ?_⟩,
    policy_positive e h grounded⟩
  have u := substituteCall env store (clauseWord e.clause) (categoryWord e.leaderClass)
    (categoryWord e.followerClass) (factWord e.method) (factWord e.authorized)
    (timingWords e h grounded).1 (timingWords e h grounded).2
  rw [← guarded_words, guarded_eq] at u
  exact u

/-! ## Examples: leader B, follower D (4 NM), clause 3-9-6(f), method and authorization yes -/

namespace Cases

def L : Ident := ⟨11, 1⟩
def F : Ident := ⟨22, 1⟩

def enc : Encounter :=
  { clause := .f396, leader := L, follower := F, leaderClass := .B, followerClass := .D,
    method := .yes, authorized := .yes, complete := true }

/-- A current sample that meets the minimum, and the follower's marker for visit 1. -/
def good : Event := .report ⟨L, F, .yes, 4000, 4200⟩
def up : Event := .liftoff F none

/-- The overall word, the timing word, and the code of the reply. -/
def words (e : Encounter) (h : List Event) (grounded : Bool) : UInt64 × UInt64 × UInt64 :=
  ((guarded e h grounded).1.overall, (guarded e h grounded).1.timing, (guarded e h grounded).2)

/-- Missing, contradicted, affirmed, and lifted states.  A meeting sample before an unobserved
liftoff, which the earlier procedure accepts, gives unknown without a source, and a marker of the
follower's aircraft on another visit is no source. -/
theorem states :
    words enc [good] false = (3, 3, 0) ∧ (host enc [good]).1.overall = 0 ∧
      words enc [.liftoff ⟨22, 2⟩ none, good] false = (3, 3, 0) ∧
      words enc [good, up] true = (4, 4, 0) ∧
      words enc [good] true = (0, 0, 0) ∧
      words enc [good, up] false = (0, 0, 0) := by
  decide +kernel

/-- The timing word stays unknown and inconsistent when the clause fails the substitution, and
the independent findings keep their words. -/
theorem withheld_findings :
    words { enc with clause := .i396 } [good] false = (1, 3, 0) ∧
      words { enc with clause := .i396 } [good, up] true = (1, 4, 0) ∧
      ((guarded enc [good] false).1.clause, (guarded enc [good] false).1.cell,
        (guarded enc [good] false).1.method, (guarded enc [good] false).1.authorization) =
        (0, 0, 0, 0) := by
  decide +kernel

end Cases

#print axioms guarded_eq
#print axioms timingWords_facts
#print axioms policy_one_source
#print axioms policy_findings
#print axioms policy_positive
#print axioms policy_timing
#print axioms series
#print axioms Cases.states
#print axioms Cases.withheld_findings

end Demos.ATC.RadarHistory.Evidence
