module

public import Demos.ATC.HabitatProof

@[expose] public section

/-! Example episodes of the links, decided in the kernel on the calls of `Demos/ATC/Habitat.lean`
and `Demos/ATC/Wildlife.lean` through `host`, with the specification's links or summary beside them
where they separate the calls; `host_summary` gives the host's words on the rest.  They build on the
episodes of `Demos/ATC/WildlifeCases.lean`, evaluated on day 900 unless a theorem names another day:
episode B, an ingestion followed by plan B in force from day 350 and the strikes of occurrence C on
day 800, with its chain and event rows.  The summaries are the words of
`Demos.ATC.Wildlife.Cases.Kinds.bits`: immediate action, assessment, plan, and review, each with bit
0 failed, 1 pending, 2 awaiting, 3 unknown, and 4 inconsistent. -/

namespace Demos.ATC.Habitat.Cases

open Demos.ATC.Wildlife

/-- Occurrence B with its assessment never submitted. -/
def occUnsubmitted : Occurrence :=
  { Wildlife.Cases.occB with
    assessment := { Wildlife.Cases.occB.assessment with submission := ⟨300, .outstanding⟩ } }

/-- A decision unsupported by an assessment submission: plan B's row reports the submission on
day 270 that the occurrence row does not have. -/
def unsupported : Episode :=
  { Wildlife.Cases.episodeB with occurrences := [occUnsubmitted, Wildlife.Cases.occC] }

/-- The same decision with plan B's row copying the outstanding submission: the decision precedes
any submission, so the determination is inconsistent, and so is whether plan B was in force. -/
def copied : Episode :=
  { unsupported with
    plans := [{ Wildlife.Cases.planB with assessed := .outstanding }, Wildlife.Cases.planC] }

/-- Occurrence C with no event row. -/
def noReview : Episode := { Wildlife.Cases.episodeB with events := [Wildlife.Cases.eventB] }

/-- A chain for occurrence C's key, whose plan was never in force. -/
def orphanChain : Episode :=
  { Wildlife.Cases.episodeB with
    periodic := Wildlife.Cases.episodeB.periodic ++
      [(3, [⟨3, .yes, .yes, 800, ⟨1164, .outstanding⟩⟩])] }

/-- Occurrence C on day 340, before plan B's implementation on day 350, with its event row
claiming a plan in force. -/
def early : Episode :=
  { Wildlife.Cases.episodeB with
    occurrences := [Wildlife.Cases.occB, { Wildlife.Cases.occC with time := 340 }]
    events := [Wildlife.Cases.eventB,
      { Wildlife.Cases.eventC with review := { Wildlife.Cases.eventC.review with start := 340 } }] }

/-- Minor damage on day 0 (key 6): no event of (b), so no assessment is required. -/
def occMinor : Occurrence :=
  { Wildlife.Cases.occD with key := 6, facts := Wildlife.Cases.minorDamage }

/-- Occurrence D, whose requirement is unknown, with no plan row and with a plan row that copies
its outstanding submission. -/
def requirementUnknown : Episode := ⟨[Wildlife.Cases.occD], [], [], []⟩

def requirementUnknownPlan : Episode :=
  ⟨[Wildlife.Cases.occD], [{ Wildlife.Cases.planC with key := 4, assessed := .outstanding }], [],
    []⟩

/-- Occurrence E, whose requirement is inconsistent, with a plan row whose copy of the submission
differs. -/
def requirementInconsistent : Episode :=
  ⟨[Wildlife.Cases.occE], [{ Wildlife.Cases.planC with key := 5, assessed := .done 1 }], [], []⟩

/-- A plan row for the minor damage, which requires no assessment. -/
def orphanPlan : Episode :=
  ⟨[occMinor], [{ Wildlife.Cases.planC with key := 6, assessed := .outstanding }], [], []⟩

/-- An event row for key 9, with no orphan chain. -/
def orphanEvent : Episode :=
  { Wildlife.Cases.episodeB with
    events := Wildlife.Cases.episodeB.events ++
      [⟨9, Wildlife.Cases.observation, .no, Wildlife.Cases.noReview 0⟩] }

/-- Occurrence C on day `t`, with its event row's review starting on that day and claiming a plan
in force. -/
def occurringOn (t : UInt64) : Episode :=
  { Wildlife.Cases.episodeB with
    occurrences := [Wildlife.Cases.occB, { Wildlife.Cases.occC with time := t }]
    events := [Wildlife.Cases.eventB,
      { Wildlife.Cases.eventC with review := { Wildlife.Cases.eventC.review with start := t } }] }

/-- Occurrence C's event row with a review start one day after the occurrence. -/
def startDiffers : Episode :=
  { Wildlife.Cases.episodeB with
    events := [Wildlife.Cases.eventB,
      { Wildlife.Cases.eventC with review := { Wildlife.Cases.eventC.review with start := 801 } }] }

/-- Occurrence C on day 950, evaluated on day 900, with an outstanding review due on day 1000. -/
def afterNow : Episode :=
  { Wildlife.Cases.episodeB with
    occurrences := [Wildlife.Cases.occB, { Wildlife.Cases.occC with time := 950 }]
    events := [Wildlife.Cases.eventB,
      { Wildlife.Cases.eventC with review := ⟨3, .yes, .yes, 950, ⟨1000, .outstanding⟩⟩ }] }

/-- Occurrence C's event row with uncertain evidence of a plan in force. -/
def claimUnknown : Episode :=
  { Wildlife.Cases.episodeB with
    events := [Wildlife.Cases.eventB, { Wildlife.Cases.eventC with inForce := .unknown }] }

def claimInconsistent : Episode :=
  { Wildlife.Cases.episodeB with
    events := [Wildlife.Cases.eventB, { Wildlife.Cases.eventC with inForce := .inconsistent }] }

/-- Plan B in force with no chain, and with a chain of no period. -/
def noChain : Episode := { Wildlife.Cases.episodeB with periodic := [] }

def emptyChain : Episode := { Wildlife.Cases.episodeB with periodic := [(2, [])] }

/-- Episodes that separate wrong calls whose summaries agree with the specification's: each
states its link words, which the theorems of `Demos/ATC/HabitatProof.lean` fix. -/
def separating : List (Episode × UInt64 × UInt64 × UInt64) :=
  let b := Wildlife.Cases.episodeB
  [(⟨[occMinor], [], [], []⟩, 0, 8, 0),
   (⟨[Wildlife.Cases.occD], [{ Wildlife.Cases.planC with key := 4, assessed := .unknown }], [],
      []⟩, 16, 8, 0),
   (⟨[Wildlife.Cases.occB],
      [Wildlife.Cases.planB, { Wildlife.Cases.planB with assessed := .done 271 }], [], []⟩, 0, 8,
      8),
   ({ b with
      occurrences := [Wildlife.Cases.occB, { Wildlife.Cases.occC with time := 900 }]
      events := [Wildlife.Cases.eventB,
        { Wildlife.Cases.eventC with review := ⟨3, .yes, .yes, 900, ⟨1000, .outstanding⟩⟩ }] },
      0, 0, 0),
   ({ Wildlife.Cases.unknownForce with
      events := [{ Wildlife.Cases.eventB with inForce := .unknown }, Wildlife.Cases.eventC] },
      0, 8, 8),
   ({ Wildlife.Cases.unknownForce with
      events := [Wildlife.Cases.eventB, { Wildlife.Cases.eventC with inForce := .unknown }] },
      0, 8, 8),
   ({ copied with
      events := [{ Wildlife.Cases.eventB with inForce := .unknown }, Wildlife.Cases.eventC] },
      0, 16, 16),
   ({ copied with
      events := [Wildlife.Cases.eventB, { Wildlife.Cases.eventC with inForce := .unknown }] },
      0, 16, 16),
   (⟨[Wildlife.Cases.occA, Wildlife.Cases.occB, Wildlife.Cases.occC],
      [Wildlife.Cases.planA, Wildlife.Cases.planB, Wildlife.Cases.planC],
      [(2, Wildlife.Cases.periodsB)],
      [⟨1, Wildlife.Cases.observation, .no, Wildlife.Cases.noReview 10⟩, Wildlife.Cases.eventB,
        Wildlife.Cases.eventC]⟩, 0, 0, 0),
   ({ b with
      periodic := [(2, [⟨2, .yes, .yes, 300, ⟨714, .done 700⟩⟩,
        ⟨2, .yes, .yes, 700, ⟨1064, .outstanding⟩⟩])] }, 0, 0, 16),
   ({ b with plans := [Wildlife.Cases.planF, Wildlife.Cases.planC], periodic := [] }, 0, 16, 16),
   ({ b with
      plans := [{ Wildlife.Cases.planB with decision := .unknown }, Wildlife.Cases.planC]
      periodic := [] }, 0, 8, 8),
   ({ b with
      plans := [{ Wildlife.Cases.planB with decision := .notNeeded 300 }, Wildlife.Cases.planC]
      periodic := [] }, 0, 16, 0),
   ({ b with plans := [Wildlife.Cases.planAwaited, Wildlife.Cases.planC], periodic := [] }, 0, 16,
      0),
   ({ b with
      plans := [{ Wildlife.Cases.planB with implementation := ⟨400, .inconsistent⟩ },
        Wildlife.Cases.planC]
      periodic := [] }, 0, 16, 16)]

/-- Plan B's row for key `k`, its decision citing that key, with the implementation `a`. -/
def planAt (k : UInt64) (a : Act) : Plan :=
  { Wildlife.Cases.planB with key := k, decisionCites := k, cites := k, implementation := ⟨400, a⟩ }

/-- Further separating episodes: uncertain claims on both event rows against unknown and
inconsistent plan rows, uncertain claims against plan rows that give no plan in force, an
inconsistent requirement whose plan row copies the submission, and a missing plan row beside an
orphan plan row, whose plan link word joins two bits. -/
def separatingMore : List (Episode × UInt64 × UInt64 × UInt64) :=
  let b := Wildlife.Cases.episodeB
  [({ Wildlife.Cases.unknownForce with
      events := [{ Wildlife.Cases.eventB with inForce := .unknown },
        { Wildlife.Cases.eventC with inForce := .unknown }] }, 0, 0, 8),
   ({ copied with
      events := [{ Wildlife.Cases.eventB with inForce := .unknown },
        { Wildlife.Cases.eventC with inForce := .unknown }] }, 0, 0, 16),
   ({ b with
      events := [{ Wildlife.Cases.eventB with inForce := .inconsistent }, Wildlife.Cases.eventC] },
      0, 0, 0),
   ({ b with
      events := [{ Wildlife.Cases.eventB with inForce := .unknown }, Wildlife.Cases.eventC] },
      0, 0, 0),
   (⟨[Wildlife.Cases.occE], [{ Wildlife.Cases.planC with key := 5, assessed := .outstanding }],
      [], []⟩, 0, 8, 0),
   (⟨[Wildlife.Cases.occD, occMinor],
      [{ Wildlife.Cases.planC with key := 6, assessed := .outstanding }], [], []⟩, 24, 8, 0)]

/-- Episode B: every link holds, and the host gives the specification's summary. -/
theorem positive :
    planLinkWord Wildlife.Cases.episodeB 900 = 0 ∧
    eventLinkWord Wildlife.Cases.episodeB 900 = 0 ∧
    chainLinkWord Wildlife.Cases.episodeB 900 = 0 ∧
    Wildlife.Cases.episodeB.planLinks = Summary.empty ∧
    Wildlife.Cases.episodeB.eventLinks 900 = Summary.empty ∧
    Wildlife.Cases.episodeB.chainLinks = Summary.empty ∧
    host Wildlife.Cases.episodeB 900 = some (0, 2, 0, 2) ∧
    (Wildlife.Cases.episodeB.summary 900).map Wildlife.Cases.Kinds.bits = some (0, 2, 0, 2) := by
  decide +kernel

/-- A decision unsupported by the occurrence's assessment submission: the plan link is
inconsistent, and so is the plan kind. -/
theorem unsupported_decision :
    planLinkWord unsupported 900 = 16 ∧ unsupported.planLinks = Summary.inconsistentOnly ∧
    host unsupported 900 = some (0, 3, 16, 2) ∧
    (unsupported.summary 900).map Wildlife.Cases.Kinds.bits = some (0, 3, 16, 2) := by
  decide +kernel

/-- The copied outstanding submission agrees with the occurrence, and the decision before it makes
the plan row, the event row's claim of a plan in force, and plan B's chain inconsistent. -/
theorem decision_before_submission :
    planLinkWord copied 900 = 0 ∧ eventLinkWord copied 900 = 16 ∧
    chainLinkWord copied 900 = 16 ∧
    copied.eventLinks 900 = Summary.inconsistentOnly ∧
    copied.chainLinks = Summary.inconsistentOnly ∧
    host copied 900 = some (0, 3, 16, 18) ∧
    (copied.summary 900).map Wildlife.Cases.Kinds.bits = some (0, 3, 16, 18) := by
  decide +kernel

/-- An occurrence with no event row: the event link is unknown. -/
theorem occurrence_without_review :
    eventLinkWord noReview 900 = 8 ∧ noReview.eventLinks 900 = Summary.unknownOnly ∧
    host noReview 900 = some (0, 2, 0, 10) ∧
    (noReview.summary 900).map Wildlife.Cases.Kinds.bits = some (0, 2, 0, 10) := by
  decide +kernel

/-- An orphan chain and a chain that starts after the implementation: the chain link is
inconsistent. -/
theorem orphan_and_mistimed_chains :
    chainLinkWord orphanChain 900 = 16 ∧ orphanChain.chainLinks = Summary.inconsistentOnly ∧
    host orphanChain 900 = some (0, 2, 0, 18) ∧
    (orphanChain.summary 900).map Wildlife.Cases.Kinds.bits = some (0, 2, 0, 18) ∧
    chainLinkWord Wildlife.Cases.lateChain 900 = 16 ∧
    Wildlife.Cases.lateChain.chainLinks = Summary.inconsistentOnly ∧
    host Wildlife.Cases.lateChain 900 = some (0, 2, 0, 18) := by
  decide +kernel

/-- An event row that claims a plan in force before the plan's implementation: the plan rows give
no plan in force on day 340, and the event link is inconsistent. -/
theorem claim_before_implementation :
    plansAt early 900 340 = Evidence.no.code ∧ early.inForceAt 340 = .no ∧
    eventLinkWord early 900 = 16 ∧ early.eventLinks 900 = Summary.inconsistentOnly ∧
    host early 900 = some (0, 2, 0, 18) ∧
    (early.summary 900).map Wildlife.Cases.Kinds.bits = some (0, 2, 0, 18) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- Further episodes of `Demos/ATC/WildlifeCases.lean`: a missing plan row, a truncated chain,
the wrong facts on an event row, a wrong claim of no plan in force, an orphan plan row, a wrong
copy of the submission, an orphan event row and chain, an unknown implementation, and repeated
occurrence keys, which leave no summary. -/
theorem wildlife_episodes :
    host Wildlife.Cases.noPlanRow 150 =
      (Wildlife.Cases.noPlanRow.summary 150).map Wildlife.Cases.Kinds.bits ∧
    host Wildlife.Cases.truncated 2000 =
      (Wildlife.Cases.truncated.summary 2000).map Wildlife.Cases.Kinds.bits ∧
    host Wildlife.Cases.wrongFacts 900 =
      (Wildlife.Cases.wrongFacts.summary 900).map Wildlife.Cases.Kinds.bits ∧
    host Wildlife.Cases.wrongInForce 900 =
      (Wildlife.Cases.wrongInForce.summary 900).map Wildlife.Cases.Kinds.bits ∧
    host Wildlife.Cases.extraPlan 900 =
      (Wildlife.Cases.extraPlan.summary 900).map Wildlife.Cases.Kinds.bits ∧
    host Wildlife.Cases.wrongCopy 900 =
      (Wildlife.Cases.wrongCopy.summary 900).map Wildlife.Cases.Kinds.bits ∧
    host Wildlife.Cases.extraRows 900 =
      (Wildlife.Cases.extraRows.summary 900).map Wildlife.Cases.Kinds.bits ∧
    host Wildlife.Cases.unknownForce 900 =
      (Wildlife.Cases.unknownForce.summary 900).map Wildlife.Cases.Kinds.bits ∧
    host Wildlife.Cases.repeated 900 = none := by
  decide +kernel

/-- The plan links under every requirement: unknown with no plan row, unknown with a plan row
that copies the submission, inconsistent with a differing copy, and no with an orphan plan row. -/
theorem plan_link_states :
    planLinkWord requirementUnknown 900 = 8 ∧ requirementUnknown.planLinks.bits = 8 ∧
    planLinkWord requirementUnknownPlan 900 = 0 ∧ requirementUnknownPlan.planLinks.bits = 0 ∧
    planLinkWord requirementInconsistent 900 = 16 ∧
    requirementInconsistent.planLinks.bits = 16 ∧
    planLinkWord orphanPlan 900 = 16 ∧ orphanPlan.planLinks.bits = 16 ∧
    host requirementUnknown 900 = some (0, 8, 8, 8) ∧
    host requirementInconsistent 900 = some (0, 16, 20, 8) ∧
    host orphanPlan 900 = some (0, 0, 16, 8) := by
  decide +kernel

/-- The event links: an orphan event row alone, an occurrence on the implementation day and the
day before, a start that alone differs, an occurrence after `now`, and uncertain claims of a plan
in force, which the specification leaves to the caller. -/
theorem event_link_states :
    eventLinkWord orphanEvent 900 = 16 ∧ chainLinkWord orphanEvent 900 = 0 ∧
    (orphanEvent.eventLinks 900).bits = 16 ∧
    eventLinkWord (occurringOn 350) 900 = 0 ∧ ((occurringOn 350).eventLinks 900).bits = 0 ∧
    eventLinkWord (occurringOn 349) 900 = 16 ∧ ((occurringOn 349).eventLinks 900).bits = 16 ∧
    eventLinkWord startDiffers 900 = 16 ∧ (startDiffers.eventLinks 900).bits = 16 ∧
    eventLinkWord afterNow 900 = 16 ∧ (afterNow.eventLinks 900).bits = 16 ∧
    eventLinkWord claimUnknown 900 = 0 ∧ (claimUnknown.eventLinks 900).bits = 0 ∧
    eventLinkWord claimInconsistent 900 = 0 ∧ (claimInconsistent.eventLinks 900).bits = 0 ∧
    host (occurringOn 350) 900 = some (0, 2, 0, 2) ∧ host afterNow 900 = some (0, 2, 0, 18) := by
  decide +kernel

/-- The chain links of a plan in force with no chain and with a chain of no period, and the
episodes of `Demos/ATC/WildlifeCases.lean` with an occurrence after `now` and with an unknown
implementation. -/
theorem chain_link_states :
    chainLinkWord noChain 900 = 8 ∧ noChain.chainLinks.bits = 8 ∧
    chainLinkWord emptyChain 900 = 8 ∧ emptyChain.chainLinks.bits = 8 ∧
    eventLinkWord Wildlife.Cases.futureOccurrence 150 = 16 ∧
    host Wildlife.Cases.futureOccurrence 150 = some (0, 0, 4, 16) ∧
    (Wildlife.Cases.futureOccurrence.summary 150).map Wildlife.Cases.Kinds.bits =
      some (0, 0, 4, 16) ∧
    chainLinkWord Wildlife.Cases.unknownForceOnly 500 = 8 ∧
    host Wildlife.Cases.unknownForceOnly 500 = some (0, 0, 8, 8) ∧
    (Wildlife.Cases.unknownForceOnly.summary 500).map Wildlife.Cases.Kinds.bits =
      some (0, 0, 8, 8) := by
  decide +kernel

/-- On day 900, each separating episode has the stated plan, event, and chain link words, which
are the words of the specification's links: an orphan-free minor damage, an unknown copy of a
submission, a repeated plan key whose second row differs, an occurrence on day 900, uncertain
claims against unknown and inconsistent plan rows, three plan rows of which one is in force, a
chain from before the implementation, and the force of an inconsistent, unknown, not needed,
awaited, or inconsistently implemented plan with no chain. -/
theorem separating_links :
    separating.all (fun x =>
      planLinkWord x.1 900 == x.2.1 && x.1.planLinks.bits == x.2.1 &&
      eventLinkWord x.1 900 == x.2.2.1 && (x.1.eventLinks 900).bits == x.2.2.1 &&
      chainLinkWord x.1 900 == x.2.2.2 && x.1.chainLinks.bits == x.2.2.2) = true := by
  decide +kernel

theorem separating_more :
    separatingMore.all (fun x =>
      planLinkWord x.1 900 == x.2.1 && x.1.planLinks.bits == x.2.1 &&
      eventLinkWord x.1 900 == x.2.2.1 && (x.1.eventLinks 900).bits == x.2.2.1 &&
      chainLinkWord x.1 900 == x.2.2.2 && x.1.chainLinks.bits == x.2.2.2) = true := by
  decide +kernel

/-- The plan rows' evidence of a plan in force when two rows give other evidence than no: plan B
in force with a plan of unknown or inconsistent force on day 800, and plans of unknown and
inconsistent force on day 200, before plan B. -/
theorem plan_rows_at :
    let b := Wildlife.Cases.episodeB
    let unknownToo : Episode :=
      { b with plans := [Wildlife.Cases.planB, planAt 9 .unknown, Wildlife.Cases.planC] }
    let inconsistentToo : Episode :=
      { b with plans := [Wildlife.Cases.planB, planAt 9 .inconsistent, Wildlife.Cases.planC] }
    let both : Episode :=
      { b with
        plans := [Wildlife.Cases.planB, planAt 9 .unknown, planAt 10 .inconsistent,
          Wildlife.Cases.planC] }
    plansAt unknownToo 900 800 = 1 ∧ unknownToo.inForceAt 800 = .yes ∧
    plansAt inconsistentToo 900 800 = 1 ∧ inconsistentToo.inForceAt 800 = .yes ∧
    plansAt both 900 200 = 3 ∧ both.inForceAt 200 = .inconsistent := by
  decide +kernel

end Demos.ATC.Habitat.Cases
