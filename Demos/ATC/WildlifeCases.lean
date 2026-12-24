module

public import Demos.ATC.WildlifeProof
public import Demos.ATC.WildlifeMeaning

@[expose] public section

/-! Example episodes of 139.337, checked by kernel evaluation.  Times are day numbers on a scale
that the caller chooses, and every deadline is the caller's: the immediate action of (a), the
completion and submission of an assessment, the submission, implementation, and inclusion of a
plan, the end of 12 consecutive months, and the review that follows an event.  Each case states
the words that the calls return and the specification's findings.

Episode A starts with an observation under (b)(4): wildlife of a size capable of an event of
(b)(1) to (3) with access to the movement area, and no strike.  Episode B starts with a covered
ingestion by an air carrier aircraft.  The host procedure for an episode at a time of evaluation
`now`, in the order of the keys of each kind:

1. For each occurrence, call `occurrence`, and pass its key with the action summary to one
   `combine` fold and with the assessment summary to a second, each from 0, 0, 0.
2. For each occurrence whose assessment is required or uncertain, call `plan` with that
   occurrence's submission and pass its key and summary to a third fold.
3. For each plan in force, call `periodic` for each period from 0, 0, 0, passing the state, and
   pass the plan's key and the final summary to a fourth fold.
4. For each occurrence, call `event` and pass its key and summary to a fifth fold.
5. Evaluate the links of the episode, `Episode.planLinks`, `Episode.eventLinks`, and
   `Episode.chainLinks`, which are functions of the specification on the typed rows and not calls
   of the module.  The kinds are the first fold (immediate action), the second (the assessment),
   the third with the plan links (the determination and the plan), and the fourth and fifth with
   the other links (the reviews).  A fold that returns 32 marks words that are malformed or keys
   that do not increase, and the episode has no summary.

`host` is this procedure, and `host_summary` proves it equal to `Episode.summary` on every episode
of canonical rows.  The theorem covers the calls and the folds through the row theorems and takes
the links from the specification. -/

namespace Demos.ATC.Wildlife.Cases

/-- Every content of (c) present. -/
def fullContents : Contents := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

/-- Every content of a plan present. -/
def fullPlan : PlanContents :=
  ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes,
    .yes, .yes, .yes, .yes, .yes, .yes⟩

/-- No plan record. -/
def noPlan : PlanContents :=
  ⟨.unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown,
    .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown,
    .unknown, .unknown, .unknown⟩

/-- An observation under (b)(4): a hazard, near the airport, capable wildlife with access, and no
aircraft. -/
def observation : Facts := ⟨.yes, .yes, .no, .no, .no, .no, .no, .yes, .yes⟩

/-- A covered ingestion: an air carrier aircraft ingested wildlife near the airport.  The size
and access of the wildlife are not reported. -/
def ingestion : Facts := ⟨.yes, .yes, .yes, .no, .no, .no, .yes, .unknown, .unknown⟩

/-- Multiple strikes to an air carrier aircraft near the airport. -/
def strikes : Facts := ⟨.yes, .yes, .yes, .yes, .no, .no, .no, .unknown, .unknown⟩

/-- Episode A, good: an observation on day 10, action on day 10, an assessment by a qualified
biologist completed on day 80 and submitted on day 90. -/
def occA : Occurrence :=
  ⟨1, 10, observation, ⟨10, .done 10⟩, .yes,
    ⟨1, .yes, .yes, .no, fullContents, ⟨100, .done 80⟩, ⟨120, .done 90⟩⟩⟩

/-- Episode A, bad: the assessment was conducted by a person who is neither a qualified biologist
nor under direct supervision, and it omits the seasonal occurrences. -/
def occA' : Occurrence :=
  ⟨1, 10, observation, ⟨10, .done 10⟩, .yes,
    ⟨1, .yes, .no, .no, { fullContents with seasonal := .no }, ⟨100, .done 80⟩,
      ⟨120, .done 90⟩⟩⟩

/-- Episode B: an ingestion on day 200, action on day 200, an assessment on day 260, submitted on
day 270. -/
def occB : Occurrence :=
  ⟨2, 200, ingestion, ⟨200, .done 200⟩, .yes,
    ⟨2, .yes, .no, .yes, fullContents, ⟨290, .done 260⟩, ⟨300, .done 270⟩⟩⟩

/-- No determination yet for episode A, after the submission on day 90. -/
def planA : Plan :=
  ⟨1, .awaiting, 0, .done 90, 0, noPlan, ⟨0, .unknown⟩, .unknown, ⟨0, .unknown⟩, ⟨0, .unknown⟩⟩

/-- Episode B, good: a plan needed on day 300, after the submission on day 270, submitted on day
320, approved on day 340, implemented on day 350, and included in the manual on day 355. -/
def planB : Plan :=
  ⟨2, .needed 300, 2, .done 270, 2, fullPlan, ⟨360, .done 320⟩, .done 340, ⟨400, .done 350⟩,
    ⟨400, .done 355⟩⟩

/-- Episode B, bad: implemented on day 335, before the approval on day 340. -/
def planB' : Plan := { planB with implementation := ⟨400, .done 335⟩ }

/-- Plan B's periods of 12 consecutive months from the implementation on day 350: a review on day
700 that covers both aspects, and an open second period. -/
def periodsB : List Review :=
  [⟨2, .yes, .yes, 350, ⟨714, .done 700⟩⟩, ⟨2, .yes, .yes, 700, ⟨1064, .outstanding⟩⟩]

/-- Bad periods from the implementation on day 335: the first review on day 720, after its
deadline, then a review in time and an open period. -/
def periodsB' : List Review :=
  [⟨2, .yes, .yes, 335, ⟨699, .done 720⟩⟩, ⟨2, .yes, .yes, 720, ⟨1084, .done 1000⟩⟩,
    ⟨2, .yes, .yes, 1000, ⟨1364, .outstanding⟩⟩]

/-- A fresh occurrence after the plan's approval: multiple strikes on day 800, with an action on
day 800 and an assessment still outstanding, due by day 950. -/
def occC : Occurrence :=
  ⟨3, 800, strikes, ⟨800, .done 800⟩, .yes,
    ⟨0, .unknown, .unknown, .unknown, ⟨.unknown, .unknown, .unknown, .unknown, .unknown, .unknown,
      .unknown, .unknown, .unknown, .unknown⟩, ⟨950, .outstanding⟩, ⟨980, .outstanding⟩⟩⟩

/-- The same occurrence evaluated with an assessment deadline of day 880. -/
def occC' : Occurrence :=
  { occC with assessment := { occC.assessment with due := ⟨880, .outstanding⟩ } }

/-- No decision for occurrence C, whose assessment was not submitted. -/
def planC : Plan := { planA with key := 3, assessed := .outstanding }

/-- The record of a review that does not apply. -/
def noReview (start : UInt64) : Review := ⟨0, .unknown, .unknown, start, ⟨start, .unknown⟩⟩

/-- The review of plan B that followed the strikes of occurrence C, on day 820. -/
def eventC : EventReview := ⟨3, strikes, .yes, ⟨3, .yes, .yes, 800, ⟨830, .done 820⟩⟩⟩

/-- Episode B's ingestion occurred before plan B was in force. -/
def eventB : EventReview := ⟨2, ingestion, .no, noReview 200⟩

/-- An observation under (b)(4) with a plan in force calls for no event review. -/
def eventA : EventReview := ⟨1, observation, .yes, noReview 10⟩

def episodeA : Episode := ⟨[occA], [planA], [], [⟨1, observation, .no, noReview 10⟩]⟩

def episodeA' : Episode := ⟨[occA'], [planA], [], [⟨1, observation, .no, noReview 10⟩]⟩

def episodeB : Episode := ⟨[occB, occC], [planB, planC], [(2, periodsB)], [eventB, eventC]⟩

def episodeB' : Episode := ⟨[occB, occC'], [planB', planC], [(2, periodsB')], [eventB, eventC]⟩

/-- An episode whose occurrence rows repeat a key. -/
def repeated : Episode := ⟨[occB, occB], [], [], []⟩

/-- Episode A without its plan row. -/
def noPlanRow : Episode := { episodeA with plans := [] }

/-- Episode B with plan B's chain cut after its first period. -/
def truncated : Episode := { episodeB with periodic := [(2, periodsB.take 1)] }

/-- Episode B with a chain that starts on day 1000 instead of the implementation on day 350. -/
def lateChain : Episode :=
  { episodeB with periodic := [(2, [⟨2, .yes, .yes, 1000, ⟨1364, .outstanding⟩⟩])] }

/-- Episode B with the event row of occurrence C carrying the facts of an observation. -/
def wrongFacts : Episode :=
  { episodeB with events := [eventB, { eventC with facts := observation }] }

/-- Episode B with the event row of occurrence C reporting no plan in force. -/
def wrongInForce : Episode := { episodeB with events := [eventB, { eventC with inForce := .no }] }

/-- Episode B with a plan row for key 9, which has no occurrence. -/
def extraPlan : Episode := { episodeB with plans := episodeB.plans ++ [{ planC with key := 9 }] }

/-- Episode B with plan B carrying a submission on day 271 instead of the occurrence's day 270. -/
def wrongCopy : Episode := { episodeB with plans := [{ planB with assessed := .done 271 }, planC] }

/-- Episode B with an event row and a chain for key 9. -/
def extraRows : Episode :=
  { episodeB with
    periodic := episodeB.periodic ++ [(9, [⟨9, .yes, .yes, 0, ⟨10, .outstanding⟩⟩])]
    events := episodeB.events ++ [⟨9, observation, .no, noReview 0⟩] }

/-- Episode B with plan B's implementation unknown, so that whether a plan was in force is
unknown. -/
def unknownForce : Episode :=
  { episodeB with plans := [{ planB with implementation := ⟨400, .unknown⟩ }, planC] }

/-- Episode A with a plan needed and an unknown implementation, and an event row whose evidence
of a plan in force is unknown, so that only the chain link reveals that the plan's force is
unknown. -/
def unknownForceOnly : Episode :=
  ⟨[occA], [{ planB with
      key := 1
      decisionCites := 1
      cites := 1
      assessed := .done 90
      implementation := ⟨400, .unknown⟩ }], [], [⟨1, observation, .unknown, noReview 10⟩]⟩

/-- Episode B whose only period ends with a review on day 700 that omits the reevaluation. -/
def deficientReview : Episode :=
  { episodeB with periodic := [(2, [⟨2, .yes, .no, 350, ⟨714, .done 700⟩⟩])] }

/-- Episode A with an occurrence on day 5000. -/
def futureOccurrence : Episode :=
  ⟨[{ occA with time := 5000 }], [planA], [], [⟨1, observation, .no, noReview 5000⟩]⟩

/-- Damage without the major repair of (b)(2), and no other event. -/
def minorDamage : Facts := ⟨.no, .yes, .yes, .no, .yes, .no, .no, .no, .no⟩

/-- Incomplete data: damage whose repair is not reported. -/
def occD : Occurrence :=
  ⟨4, 0, { minorDamage with major := .unknown }, ⟨0, .unknown⟩, .unknown,
    ⟨0, .unknown, .unknown, .unknown, fullContents, ⟨500, .outstanding⟩, ⟨520, .outstanding⟩⟩⟩

/-- Conflicting evidence: reports disagree whether an engine ingested wildlife. -/
def occE : Occurrence :=
  ⟨5, 0, { ingestion with ingestion := .inconsistent, hazard := .no }, ⟨0, .unknown⟩, .unknown,
    ⟨0, .unknown, .unknown, .unknown, fullContents, ⟨500, .outstanding⟩, ⟨520, .outstanding⟩⟩⟩

/-- An assessment record that cites another occurrence. -/
def occF : Occurrence := { occB with assessment := { occB.assessment with cites := 9 } }

/-- A decision record that cites another occurrence. -/
def planF : Plan := { planB with decisionCites := 9 }

/-- The word results of the host procedure: the folds of rows and the episode's links. -/
def foldRows (rows : List (UInt64 × UInt64)) : UInt64 × UInt64 × UInt64 :=
  rows.foldl (fun s r => combine s.1 s.2.1 s.2.2 r.1 r.2) (0, 0, 0)

def chainWords (key : UInt64) (rs : List Review) (now : UInt64) : UInt64 × UInt64 × UInt64 :=
  rs.foldl (fun s r =>
    let x := periodic s.1 s.2.1 s.2.2 key r.cites r.word r.start r.due.deadline r.due.act.status
      r.due.act.time now
    (x.1, x.2.1, x.2.2.1)) (0, 0, 0)

def Kinds.bits (k : Kinds) : UInt64 × UInt64 × UInt64 × UInt64 :=
  (k.action.bits, k.assessment.bits, k.plan.bits, k.review.bits)

/-- The host procedure: the summaries of the immediate actions, the assessments, the plans with
their links, and the reviews with their links, or none when a fold returns 32. -/
def host (e : Episode) (now : UInt64) : Option (UInt64 × UInt64 × UInt64 × UInt64) :=
  let a := (foldRows (e.occurrences.map fun o => (o.key, (o.call now).2.2.2.2.2.1))).2.2
  let b := (foldRows (e.occurrences.map fun o => (o.key, (o.call now).2.2.2.2.2.2))).2.2
  let c := (foldRows (e.plans.map fun p => (p.key, (p.call now).2.2.2.2.2.2))).2.2
  let d := (foldRows (e.periodic.map fun kr => (kr.1, (chainWords kr.1 kr.2 now).2.2))).2.2
  let f := (foldRows (e.events.map fun r => (r.key, (r.call now).2.2.2))).2.2
  if a == 32 || b == 32 || c == 32 || d == 32 || f == 32 then none
  else some (a, b, c ||| e.planLinks.bits, d ||| (f ||| ((e.eventLinks now).or e.chainLinks).bits))

/-- Plan B with the approval, the implementation, and the inclusion outstanding. -/
def planAwaited : Plan :=
  { planB with
    approval := .outstanding
    implementation := ⟨400, .outstanding⟩
    manual := ⟨400, .outstanding⟩ }

/-- Plan B never submitted. -/
def planUnsubmitted : Plan := { planAwaited with submission := ⟨360, .outstanding⟩ }

/-! The host procedure on every episode. -/

theorem combine_refused (k b : UInt64) : combine 0 0 32 k b = (0, 0, 32) := by
  simp [combine, tallyOk]

/-- A fold of `combine` over the words of rows gives the words of their composition, or 32 when
the keys do not increase strictly. -/
theorem fold_rows (rows : List (UInt64 × Summary)) :
    foldRows (rows.map fun r => (r.1, r.2.bits)) = Tally.wordsOr (tally rows) := by
  have step : ∀ (o : Option Tally),
      (rows.map fun r => (r.1, r.2.bits)).foldl (fun s r => combine s.1 s.2.1 s.2.2 r.1 r.2)
          (Tally.wordsOr o) = Tally.wordsOr (rows.foldl tallyStep o) := by
    induction rows with
    | nil => intro o; rfl
    | cons r rs ih =>
      intro o
      simp only [List.map_cons, List.foldl_cons]
      rw [← ih]
      congr 1
      cases o with
      | none => simp [tallyStep, combine, tallyOk, Tally.wordsOr]
      | some t =>
        have e := tally_row t r.1 r.2
        simp only [Tally.call, Tally.results] at e
        rw [show Tally.wordsOr (some t) = t.words from rfl,
          show tallyStep (some t) r = t.add r.1 r.2 from rfl, e]
  have := step (some Tally.initial)
  unfold foldRows tally
  rw [show (fun t r => t.bind fun t => t.add r.1 r.2) = tallyStep from rfl, ← this]
  rfl

/-- The calls of one chain give the words of its run. -/
theorem chain_words (key : UInt64) (rs : List Review) (now : UInt64)
    (h : ∀ r ∈ rs, r.Canonical now) :
    chainWords key rs now = (Chain.initial.run key rs now).words := by
  have step : ∀ c : Chain, rs.foldl (fun s r =>
        let x := periodic s.1 s.2.1 s.2.2 key r.cites r.word r.start r.due.deadline
          r.due.act.status r.due.act.time now
        (x.1, x.2.1, x.2.2.1)) c.words = (rs.foldl (fun c r => c.step key r now) c).words := by
    induction rs with
    | nil => intro c; rfl
    | cons r rs ih =>
      intro c
      simp only [List.foldl_cons]
      rw [← ih (fun x hx => h x (.tail _ hx)) (c.step key r now)]
      congr 1
      have e := periodic_row r key c now (h r (.head _))
      simp only [Review.call, Review.results] at e
      simp only [e]
  have := step Chain.initial
  unfold chainWords Chain.run
  rw [← this]
  rfl

theorem bits_ne (s : Summary) : (s.bits == 32) = false := by
  have := bits_lt s
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h
  rw [h] at this
  exact absurd this (by decide)

/-- The host procedure computes the episode's summary for every episode of canonical rows: the
words of the five folds and the links give the kinds' summaries, and no summary when the keys of
a kind do not increase strictly. -/
theorem host_summary (e : Episode) (now : UInt64)
    (ho : ∀ o ∈ e.occurrences, o.Canonical now) (hp : ∀ p ∈ e.plans, p.Canonical now)
    (hc : ∀ kr ∈ e.periodic, ∀ r ∈ kr.2, r.Canonical now)
    (he : ∀ r ∈ e.events, r.review.Canonical now) :
    host e now = (e.summary now).map Kinds.bits := by
  have r0 : (e.occurrences.map fun o => (o.key, (o.call now).2.2.2.2.2.1)) =
      (e.occurrences.map fun o => (o.key, o.actionSummary now)).map fun r => (r.1, r.2.bits) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro o m
    simp [occurrence_row o now (ho o m), Occurrence.results]
  have r1 : (e.occurrences.map fun o => (o.key, (o.call now).2.2.2.2.2.2)) =
      (e.occurrences.map fun o => (o.key, o.assessmentSummary now)).map
        fun r => (r.1, r.2.bits) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro o m
    simp [occurrence_row o now (ho o m), Occurrence.results]
  have r2 : (e.plans.map fun p => (p.key, (p.call now).2.2.2.2.2.2)) =
      (e.plans.map fun p => (p.key, p.summary now)).map fun r => (r.1, r.2.bits) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro p m
    simp [plan_row p now (hp p m), Plan.results]
  have r3 : (e.periodic.map fun kr => (kr.1, (chainWords kr.1 kr.2 now).2.2)) =
      (e.periodic.map fun kr => (kr.1, (Chain.initial.run kr.1 kr.2 now).seen)).map
        fun r => (r.1, r.2.bits) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro kr m
    simp [chain_words kr.1 kr.2 now (hc kr m), Chain.words]
  have r4 : (e.events.map fun r => (r.key, (r.call now).2.2.2)) =
      (e.events.map fun r => (r.key, (r.finding now).summary)).map fun r => (r.1, r.2.bits) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro r m
    simp [event_row r now (he r m), EventReview.results]
  unfold host
  simp only [r0, r1, r2, r3, r4, fold_rows]
  unfold Episode.summary Episode.rows
  simp only
  cases tally (e.occurrences.map fun o => (o.key, o.actionSummary now)) <;>
    cases tally (e.occurrences.map fun o => (o.key, o.assessmentSummary now)) <;>
    cases tally (e.plans.map fun p => (p.key, p.summary now)) <;>
    cases tally (e.periodic.map fun kr => (kr.1, (Chain.initial.run kr.1 kr.2 now).seen)) <;>
    cases tally (e.events.map fun r => (r.key, (r.finding now).summary)) <;>
    simp [Tally.wordsOr, Tally.words, bits_ne, Kinds.bits, or_bits]

/-! Episode A: an observation under (b)(4). -/

/-- The observation requires an assessment through (b)(4) alone, with no strike, and is no event
of (b)(1) to (3).  On day 150 the good version meets (a), the assessment with every content, and
its submission. -/
theorem observation_episode :
    observation.required = .yes ∧ observation.observed = .yes ∧ observation.event = .no ∧
      observation.strikes = .no ∧ occA.call 150 = (2473, 1, 1, 153391689, 1, 0, 0) ∧
      occA.assessmentFinding 150 = .met := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The bad version's assessment does not count: its conductor does not qualify and it omits the
seasonal occurrences.  It is pending on day 95, before its deadline of day 100, and failed on day
150, while the submission of the record is met.  An assessment that omits the species fails, and
a submission on day 70, before the assessment's completion on day 80, is inconsistent. -/
theorem observation_bad :
    occA'.call 95 = (2473, 1, 2, 154178121, 1, 0, 2) ∧
      occA'.call 150 = (2473, 1, 4, 154178121, 1, 0, 1) ∧
      occA'.contentFindings =
        [.met, .met, .met, .met, .met, .met, .failed, .met, .met, .met] ∧
      Occurrence.call
          { occA with assessment := { occA.assessment with
            contents := { fullContents with species := .no } } } 150 =
        (2473, 1, 4, 153391713, 1, 0, 1) ∧
      Occurrence.call
          { occA with assessment := { occA.assessment with submission := ⟨120, .done 70⟩ } } 150 =
        (2473, 1, 1, 153391689, 6, 0, 16) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- No determination yet after the submission: every duty of the plan awaits the Administrator.
Before the submission, no duty of the plan applies. -/
theorem no_determination_yet :
    planA.call 400 = (1, 3, 3, 3, 3, 0, 4) ∧ planA.implementationFinding 400 = .awaiting ∧
      planC.call 900 = (1, 0, 0, 0, 0, 0, 0) := by
  decide +kernel

/-! Episode B: a covered ingestion. -/

/-- The ingestion requires an assessment through (b)(3) and is an event of (b)(1) to (3), while
the unreported size and access of the wildlife leave (b)(4) unknown. -/
theorem ingestion_episode :
    ingestion.required = .yes ∧ ingestion.ingested = .yes ∧ ingestion.event = .yes ∧
      ingestion.observed = .unknown ∧ occB.call 400 = (1129, 1, 1, 153391689, 1, 0, 0) := by
  decide +kernel

/-- A documented decision that a plan is needed, with the plan submitted, approved, implemented
after the approval, and included in the manual. -/
theorem documented_decision :
    planB.call 500 = (2, 1, 1, 1, 1, 1317624576693539401, 0) ∧
      planB.implementationFinding 500 = .met := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The order of (e): implementation on day 335 before the approval on day 340 fails; on the same
day as the approval it is unknown; with the approval outstanding after the submission it fails and
an outstanding implementation awaits; an approval before the plan's submission is inconsistent; an
implementation before the plan's submission fails whatever the approval evidence; an unsubmitted
plan has no approval to await, and its outstanding implementation fails after its deadline; an
inclusion in the manual before the approval fails; a decision before the assessment's submission
is inconsistent; and a plan submitted before the determination is inconsistent. -/
theorem plan_order :
    planB'.call 500 = (2, 1, 1, 4, 1, 1317624576693539401, 1) ∧
      ({ planB with implementation := ⟨400, .done 340⟩ } : Plan).call 500 =
        (2, 1, 1, 5, 1, 1317624576693539401, 8) ∧
      ({ planB with approval := .outstanding } : Plan).call 500 =
        (2, 1, 3, 4, 4, 1317624576693539401, 5) ∧
      planAwaited.call 500 = (2, 1, 3, 3, 3, 1317624576693539401, 4) ∧
      ({ planB with approval := .done 310 } : Plan).call 500 =
        (2, 1, 6, 6, 6, 1317624576693539401, 16) ∧
      ({ planB with implementation := ⟨400, .done 315⟩, approval := .unknown } : Plan).call 500 =
        (2, 1, 5, 4, 5, 1317624576693539401, 9) ∧
      planUnsubmitted.call 500 = (2, 4, 0, 4, 4, 0, 1) ∧
      ({ planB with manual := ⟨400, .done 338⟩ } : Plan).call 500 =
        (2, 1, 1, 1, 4, 1317624576693539401, 1) ∧
      ({ planB with assessed := .done 310 } : Plan).call 500 = (4, 6, 6, 6, 6, 0, 16) ∧
      ({ planB with submission := ⟨360, .done 290⟩ } : Plan).call 500 = (2, 6, 6, 6, 6, 0, 16) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- Plan B's periodic reviews on day 900: the first period met and the second open. -/
theorem periodic_reviews :
    chainWords 2 periodsB 900 = (0, 2, 2) ∧
      (Chain.initial.run 2 periodsB 900).seen = ⟨false, true, false, false, false⟩ ∧
      (⟨2, .yes, .yes, 350, ⟨714, .done 700⟩⟩ : Review).call 2 Chain.initial 900 =
        (700, 1, 0, 1, 9) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- A late review stays a failure after a later review in time.  A review that omits the aspects
to reevaluate does not count: pending before the deadline and failed after it, and it closes the
chain, so that a further period is inconsistent. -/
theorem review_failures :
    chainWords 2 periodsB' 1100 = (0, 2, 3) ∧
      (Chain.initial.run 2 periodsB' 1100).seen.failed = true ∧
      chainWords 2 [⟨2, .yes, .no, 350, ⟨714, .done 700⟩⟩] 710 = (0, 2, 2) ∧
      chainWords 2 [⟨2, .yes, .no, 350, ⟨714, .done 700⟩⟩] 800 = (0, 2, 1) ∧
      chainWords 2 [⟨2, .yes, .yes, 350, ⟨714, .outstanding⟩⟩] 800 = (0, 2, 1) ∧
      chainWords 2 [⟨2, .yes, .no, 350, ⟨714, .done 700⟩⟩,
        ⟨2, .yes, .yes, 700, ⟨1064, .done 900⟩⟩] 1000 = (900, 1, 17) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The presence of the review procedure in the plan and the execution of the reviews are
separate: a plan without the periodic procedure fails its submission while its reviews are met,
and plan B, which has the procedure, meets its submission while a missed review fails. -/
theorem procedure_and_execution :
    ({ planB with contents := { fullPlan with periodic := .no } } : Plan).call 500 =
      (2, 4, 1, 1, 1, 1317730129809805897, 1) ∧
      chainWords 2 periodsB 900 = (0, 2, 2) ∧
      planB.call 500 = (2, 1, 1, 1, 1, 1317624576693539401, 0) ∧
      chainWords 2 [⟨2, .yes, .yes, 350, ⟨714, .outstanding⟩⟩] 800 = (0, 2, 1) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- A fresh occurrence after the plan's approval: the strikes of occurrence C require their own
assessment, pending on day 900 and failed under a deadline of day 880, whatever plan B's
approval, and call for a review of plan B, met on day 820.  Its decision is not yet made, and its
plan duties do not apply before its assessment is submitted. -/
theorem fresh_occurrence :
    occC.call 900 = (1189, 1, 2, 0, 2, 0, 2) ∧ occC'.call 900 = (1189, 1, 4, 0, 2, 0, 3) ∧
      strikes.event = .yes ∧ eventC.call 900 = (1, 1, 9, 0) ∧
      planC.call 900 = (1, 0, 0, 0, 0, 0, 0) := by
  decide +kernel

/-- The event review does not apply to an observation under (b)(4) with a plan in force, or to an
ingestion that occurred before the plan was in force. -/
theorem event_review_scope :
    eventA.call 900 = (2, 0, 0, 0) ∧ eventA.finding 900 = .notApplicable ∧
      eventB.call 900 = (2, 0, 0, 0) := by
  decide +kernel

/-! Incomplete and conflicting evidence. -/

set_option synthInstance.maxSize 4096 in
/-- Damage without the major repair of (b)(2) requires no assessment.  Damage whose repair is not
reported leaves the requirement unknown, and conflicting reports of an ingestion make it
inconsistent.  An assessment record or a decision record that cites another occurrence is
inconsistent evidence. -/
theorem uncertain_evidence :
    minorDamage.required = .no ∧
      Occurrence.call ⟨6, 0, minorDamage, ⟨0, .unknown⟩, .unknown,
        ⟨0, .unknown, .unknown, .unknown, fullContents, ⟨500, .outstanding⟩,
          ⟨520, .outstanding⟩⟩⟩ 600 = (2730, 0, 0, 0, 0, 0, 0) ∧
      occD.call 600 = (648, 0, 5, 0, 5, 0, 8) ∧ occE.call 600 = (3307, 0, 6, 0, 6, 0, 16) ∧
      occF.call 400 = (1129, 1, 6, 0, 6, 0, 16) ∧ planF.call 500 = (4, 6, 6, 6, 6, 0, 16) := by
  decide +kernel

/-! Composition. -/

set_option synthInstance.maxSize 4096 in
/-- The host procedure on the episodes, with the four kinds of immediate action, assessment,
plan, and review: episode A awaits the determination, and its bad version also has a failed
assessment; episode B has a pending assessment and a pending review on day 900, and its bad
version keeps the failures of the implementation before the approval, the late review, and the
assessment of occurrence C; rows that repeat a key give no summary.  A missing plan row makes the
plan kind unknown, a chain cut before its open period makes the review kind unknown, and a chain
that starts away from the implementation or an event row with other facts or other evidence of a
plan in force makes it inconsistent. -/
theorem episodes :
    host episodeA 150 = some (0, 0, 4, 0) ∧
      episodeA.summary 150 = some ⟨⟨false, false, false, false, false⟩,
        ⟨false, false, false, false, false⟩, ⟨false, false, true, false, false⟩,
        ⟨false, false, false, false, false⟩⟩ ∧
      host episodeA' 150 = some (0, 1, 4, 0) ∧ host episodeB 900 = some (0, 2, 0, 2) ∧
      host episodeB' 1100 = some (0, 1, 1, 3) ∧ host repeated 400 = none ∧
      repeated.summary 400 = none ∧ host noPlanRow 150 = some (0, 0, 8, 0) ∧
      host truncated 2000 = some (0, 1, 0, 8) ∧ host lateChain 900 = some (0, 2, 0, 18) ∧
      host wrongFacts 900 = some (0, 2, 0, 18) ∧ host wrongInForce 900 = some (0, 2, 0, 18) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The links of episode B: a plan row for a key with no occurrence or a plan row whose copy of
the assessment's submission differs makes the plan kind inconsistent; an event row and a chain
for a key with no occurrence or plan make the review kind inconsistent; a plan whose
implementation evidence is unknown leaves the plan and review kinds unknown; a chain that ends
with a review that omits the reevaluation is complete, so that the review kind is failed alone;
an occurrence after the time of evaluation makes the review kind inconsistent; and a plan whose
implementation is unknown leaves the review kind unknown through the chain link alone. -/
theorem links :
    host extraPlan 900 = some (0, 2, 16, 2) ∧ host wrongCopy 900 = some (0, 2, 16, 2) ∧
      host extraRows 900 = some (0, 2, 0, 19) ∧ host unknownForce 900 = some (0, 2, 8, 10) ∧
      host deficientReview 900 = some (0, 2, 0, 1) ∧
      host futureOccurrence 150 = some (0, 0, 4, 16) ∧
      host unknownForceOnly 500 = some (0, 0, 8, 8) := by
  decide +kernel

/-! Malformed words. -/

set_option synthInstance.maxSize 4096 in
/-- Malformed words: a facts word of 18 bits or more, an action time after `now`, a time with an
outstanding action, a decision status 5, a time with no decision yet, a plan word of 42 bits or
more, a submission of the assessment after `now`, a known word 3, an expected start without a
known start, a summary of 32, a coverage word of 16, a review before its period, an evidence word
4, a composition with a known word 2, and a composition whose next key does not exceed the
last. -/
theorem malformed :
    occurrence 1 262144 10 2 10 1 1 0 100 2 80 120 2 90 150 = (0, 7, 7, 0, 7, 32, 32) ∧
      occurrence 1 92837 10 2 200 1 1 0 100 2 80 120 2 90 150 = (0, 7, 7, 0, 7, 32, 32) ∧
      occurrence 1 92837 10 1 5 1 1 0 100 2 80 120 2 90 150 = (0, 7, 7, 0, 7, 32, 32) ∧
      plan 2 5 0 2 2 270 2 0 360 2 320 2 340 400 2 350 400 2 355 500 = (7, 7, 7, 7, 7, 0, 32) ∧
      plan 2 1 7 2 2 270 2 0 360 2 320 2 340 400 2 350 400 2 355 500 = (7, 7, 7, 7, 7, 0, 32) ∧
      plan 2 2 300 2 2 270 2 4398046511104 360 2 320 2 340 400 2 350 400 2 355 500 =
        (7, 7, 7, 7, 7, 0, 32) ∧
      plan 2 2 300 2 2 600 2 0 360 2 320 2 340 400 2 350 400 2 355 500 =
        (7, 7, 7, 7, 7, 0, 32) ∧
      periodic 0 3 0 2 2 5 350 714 2 700 900 = (0, 0, 32, 7, 0) ∧
      periodic 5 0 0 2 2 5 350 714 2 700 900 = (0, 0, 32, 7, 0) ∧
      periodic 0 0 32 2 2 5 350 714 2 700 900 = (0, 0, 32, 7, 0) ∧
      periodic 0 0 0 2 2 16 350 714 2 700 900 = (0, 0, 32, 7, 0) ∧
      periodic 0 0 0 2 2 5 350 714 2 300 900 = (0, 0, 32, 7, 0) ∧
      event 3 10837 4 3 5 800 830 2 820 900 = (7, 7, 0, 32) ∧
      combine 5 1 1 5 0 = (0, 0, 32) ∧ combine 0 0 32 6 2 = (0, 0, 32) ∧
      combine 0 0 0 6 32 = (0, 0, 32) ∧ combine 3 0 0 6 0 = (0, 0, 32) ∧
      combine 0 2 0 6 0 = (0, 0, 32) ∧ combine 5 1 1 6 2 = (6, 1, 3) := by
  decide +kernel

end Demos.ATC.Wildlife.Cases
