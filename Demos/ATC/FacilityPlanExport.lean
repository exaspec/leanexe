module

public import Demos.ATC.FacilityPlan
public import Demos.ATC.FacilityPlanVerified
public import Verified.Call

@[expose] public section

/-! The exports of `atcFacilityPlan.wasm`.  Every export takes the identity word first and returns
it first, then one code per finding: 1 when the finding holds and 2 when it does not, and 0 for
every finding when a word is malformed.  A 2 is a failed requirement, except for the
recommendation exports, where it records a recommendation not followed.
`Demos.ATC.FacilityPlanWords` lists the words of each export.

| Export | Index | Words after the identity word | Findings | Force |
|---|---|---|---|---|
| `nonvisibility` | 7 | 3 | 2 | requirement |
| `selection` | 8 | 7 | 4 | requirement |
| `factor` | 9 | 3 | 1 | requirement |
| `authority` | 10 | 1 | 1 | requirement |
| `opening` | 11 | 8 | 3 | requirement |
| `suggestion` | 12 | 3 | 1 | recommendation |
| `report` | 13 | 8 | 1 | requirement |
| `waiver` | 14 | 7 | 1 | requirement |
| `reversion` | 15 | 3 | 1 | requirement |
| `smgcs` | 16 | 5 | 3 | requirement |
| `pofz` | 17 | 5 | 2 | requirement |
| `deicePlan` | 18 | 8 | 5 | requirement |
| `deiceContent` | 19 | 3 | 2 | requirement |
| `deiceTraining` | 20 | 6 | 1 | requirement |
| `deiceEvent` | 21 | 6 | 3 | requirement |
| `deiceRelease` | 22 | 8 | 3 | requirement |
| `deiceCapacity` | 23 | 4 | 2 | requirement |
| `deiceAdvice` | 24 | 5 | 2 | recommendation |

`Demos.ATC.FacilityPlan.Behavior` states the reply of every export on every word.
`Demos.ATC.FacilityPlan.ready_calls` and `Demos.ATC.FacilityPlan.factors_calls` state the
findings that a host combines from several calls.  Every call keeps the store, and the identity
word is arbitrary. -/

namespace Demos.ATC.FacilityPlan

open Wasm LeanExe.Pipeline

/-- Every run of function `k` on the words `args`, in host order, returns the words `res` in
host order and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args res : List UInt64) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (res.map Value.i64).reverse

def Reply1.list (r : Reply1) : List UInt64 := [r.id, r.a]

def Reply2.list (r : Reply2) : List UInt64 := [r.id, r.a, r.b]

def Reply3.list (r : Reply3) : List UInt64 := [r.id, r.a, r.b, r.c]

def Reply4.list (r : Reply4) : List UInt64 := [r.id, r.a, r.b, r.c, r.d]

def Reply5.list (r : Reply5) : List UInt64 := [r.id, r.a, r.b, r.c, r.d, r.e]

/-! Calls. -/

theorem call_nonvisibility (env : HostEnv Unit) (store : Store Unit) (id covered coordinated issued
    : UInt64) :
    Returned compiled.module env store 7 [id, covered, coordinated, issued]
      (nonvisibility id covered coordinated issued).list := by
  have h := compiled.nonvisibility.pure env store (id, covered, coordinated, issued)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_selection (env : HostEnv Unit) (store : Store Unit) (id selector delegation affected
    coordinated competing windFirst compliant : UInt64) :
    Returned compiled.module env store 8 [id, selector, delegation, affected, coordinated,
      competing, windFirst, compliant]
      (selection id selector delegation affected coordinated competing windFirst compliant).list :=
        by
  have h := compiled.selection.pure env store (id, selector, delegation, affected, coordinated,
    competing, windFirst, compliant)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_factor (env : HostEnv Unit) (store : Store Unit) (id item known considered : UInt64) :
    Returned compiled.module env store 9 [id, item, known, considered]
      (factor id item known considered).list := by
  have h := compiled.factor.pure env store (id, item, known, considered)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_authority (env : HostEnv Unit) (store : Store Unit) (id actor : UInt64) :
    Returned compiled.module env store 10 [id, actor]
      (authority id actor).list := by
  have h := compiled.authority.pure env store (id, actor)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_opening (env : HostEnv Unit) (store : Store Unit) (id party authority responsibility
    procedures checklist named aids mandatory : UInt64) :
    Returned compiled.module env store 11 [id, party, authority, responsibility, procedures,
      checklist, named, aids, mandatory]
      (opening id party authority responsibility procedures checklist named aids mandatory).list :=
        by
  have h := compiled.opening.pure env store (id, party, authority, responsibility, procedures,
    checklist, named, aids, mandatory)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_suggestion (env : HostEnv Unit) (store : Store Unit) (id item relevant included :
    UInt64) :
    Returned compiled.module env store 12 [id, item, relevant, included]
      (suggestion id item relevant included).list := by
  have h := compiled.suggestion.pure env store (id, item, relevant, included)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_report (env : HostEnv Unit) (store : Store Unit) (id airport runway number action
    airport' runway' number' action' : UInt64) :
    Returned compiled.module env store 13 [id, airport, runway, number, action, airport', runway',
      number', action']
      (report id airport runway number action airport' runway' number' action').list := by
  have h := compiled.report.pure env store (id, airport, runway, number, action, airport', runway',
    number', action')
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_waiver (env : HostEnv Unit) (store : Store Unit) (id waived manager automated backup
    directive clear alternatives : UInt64) :
    Returned compiled.module env store 14 [id, waived, manager, automated, backup, directive, clear,
      alternatives]
      (waiver id waived manager automated backup directive clear alternatives).list := by
  have h := compiled.waiver.pure env store (id, waived, manager, automated, backup, directive,
    clear, alternatives)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_reversion (env : HostEnv Unit) (store : Store Unit) (id inEffect lost reverted :
    UInt64) :
    Returned compiled.module env store 15 [id, inEffect, lost, reverted]
      (reversion id inEffect lost reverted).list := by
  have h := compiled.reversion.pure env store (id, inEffect, lost, reverted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_smgcs (env : HostEnv Unit) (store : Store Unit) (id covered participated planned
    briefed contained : UInt64) :
    Returned compiled.module env store 16 [id, covered, participated, planned, briefed, contained]
      (smgcs id covered participated planned briefed contained).list := by
  have h := compiled.smgcs.pure env store (id, covered, participated, planned, briefed, contained)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_pofz (env : HostEnv Unit) (store : Store Unit) (id applies airports standards within
    relocated : UInt64) :
    Returned compiled.module env store 17 [id, applies, airports, standards, within, relocated]
      (pofz id applies airports standards within relocated).list := by
  have h := compiled.pofz.pure env store (id, applies, airports, standards, within, relocated)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_deicePlan (env : HostEnv Unit) (store : Store Unit) (id requested participates center
    annual triggers notices atcTrigger submitted : UInt64) :
    Returned compiled.module env store 18 [id, requested, participates, center, annual, triggers,
      notices, atcTrigger, submitted]
      (deicePlan id requested participates center annual triggers notices atcTrigger submitted).list
        := by
  have h := compiled.deicePlan.pure env store (id, requested, participates, center, annual,
    triggers, notices, atcTrigger, submitted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_deiceContent (env : HostEnv Unit) (store : Store Unit) (id requested strategies
    feedback : UInt64) :
    Returned compiled.module env store 19 [id, requested, strategies, feedback]
      (deiceContent id requested strategies feedback).list := by
  have h := compiled.deiceContent.pure env store (id, requested, strategies, feedback)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_deiceTraining (env : HostEnv Unit) (store : Store Unit) (id requested kind delivered
    operations icing queue : UInt64) :
    Returned compiled.module env store 20 [id, requested, kind, delivered, operations, icing, queue]
      (deiceTraining id requested kind delivered operations icing queue).list := by
  have h := compiled.deiceTraining.pure env store (id, requested, kind, delivered, operations,
    icing, queue)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_deiceEvent (env : HostEnv Unit) (store : Store Unit) (id requested event coordinated
    forwarded imbalance adjusted : UInt64) :
    Returned compiled.module env store 21 [id, requested, event, coordinated, forwarded, imbalance,
      adjusted]
      (deiceEvent id requested event coordinated forwarded imbalance adjusted).list := by
  have h := compiled.deiceEvent.pure env store (id, requested, event, coordinated, forwarded,
    imbalance, adjusted)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_deiceRelease (env : HostEnv Unit) (store : Store Unit) (id requested edct compliant
    treated stopped released believes notified : UInt64) :
    Returned compiled.module env store 22 [id, requested, edct, compliant, treated, stopped,
      released, believes, notified]
      (deiceRelease id requested edct compliant treated stopped released believes notified).list :=
        by
  have h := compiled.deiceRelease.pure env store (id, requested, edct, compliant, treated, stopped,
    released, believes, notified)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_deiceCapacity (env : HostEnv Unit) (store : Store Unit) (id requested reduced allocated
    automatic : UInt64) :
    Returned compiled.module env store 23 [id, requested, reduced, allocated, automatic]
      (deiceCapacity id requested reduced allocated automatic).list := by
  have h := compiled.deiceCapacity.pure env store (id, requested, reduced, allocated, automatic)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_deiceAdvice (env : HostEnv Unit) (store : Store Unit) (id covered developed requested
    gateInPlan gateHeld : UInt64) :
    Returned compiled.module env store 24 [id, covered, developed, requested, gateInPlan, gateHeld]
      (deiceAdvice id covered developed requested gateInPlan gateHeld).list := by
  have h := compiled.deiceAdvice.pure env store (id, covered, developed, requested, gateInPlan,
    gateHeld)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl


/-! Every export on every word. -/

/-- The reply of every export on every word: the identity word and the `verdict` of each finding,
which is 0 when a word is malformed, 1 when the finding's predicate holds, and 2 otherwise.  The
release finding of `deiceRelease` is the one-way implication of `Demos.ATC.FacilityPlan.Release`:
a 1 during an applicable ground stop requires and authorizes no release. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ id covered coordinated issued,
      let V := Bit covered ∧ Bit coordinated ∧ Bit issued
      Returned mod env store 7 [id, covered, coordinated, issued]
        [id, verdict V (NonvisibilityCoordination (Holds covered) (Holds coordinated)),
          verdict V (NonvisibilityLetter (Holds covered) (Holds issued))]) ∧
    (∀ id selector delegation affected coordinated competing windFirst compliant,
      let V := Within selector 1 3 ∧ Bit delegation ∧ Bit affected ∧ Bit coordinated ∧
        Bit competing ∧ Bit windFirst ∧ Bit compliant
      Returned mod env store 8 [id, selector, delegation, affected, coordinated, competing,
        windFirst, compliant]
        [id, verdict V (Selector selector.toNat (Holds delegation)),
          verdict V (AffectedCoordination (Holds affected) (Holds coordinated)),
          verdict V (WindPreference (Holds competing) (Holds windFirst)),
          verdict V (Compliance (Holds compliant))]) ∧
    (∀ id item known considered,
      let V := Within item 1 7 ∧ Bit known ∧ Bit considered
      Returned mod env store 9 [id, item, known, considered]
        [id, verdict V (Factor (Holds known) (Holds considered))]) ∧
    (∀ id actor,
      let V := Within actor 0 5
      Returned mod env store 10 [id, actor]
        [id, verdict V (Authorized actor.toNat)]) ∧
    (∀ id party authority responsibility procedures checklist named aids mandatory,
      let V := Within party 0 5 ∧ Bit authority ∧ Bit responsibility ∧ Bit procedures ∧
        Bit checklist ∧ Bit named ∧ Bit aids ∧ Bit mandatory
      Returned mod env store 11 [id, party, authority, responsibility, procedures, checklist, named,
        aids, mandatory]
        [id, verdict V (Agreement party.toNat (Holds authority) (Holds responsibility) (Holds
            procedures)),
          verdict V (Checklist (Holds checklist) (Holds named)),
          verdict V (MemoryAids (Holds aids) (Holds mandatory))]) ∧
    (∀ id item relevant included,
      let V := Within item 1 12 ∧ Bit relevant ∧ Bit included
      Returned mod env store 12 [id, item, relevant, included]
        [id, verdict V (Suggested (Holds relevant) (Holds included))]) ∧
    (∀ id airport runway number action airport' runway' number' action',
      let V := Within action 1 2 ∧ Within action' 1 2
      Returned mod env store 13 [id, airport, runway, number, action, airport', runway', number',
        action']
        [id, verdict V (Matches ⟨airport.toNat, runway.toNat, number.toNat, action.toNat⟩
            ⟨airport'.toNat, runway'.toNat, number'.toNat, action'.toNat⟩)]) ∧
    (∀ id waived manager automated backup directive clear alternatives,
      let V := Bit waived ∧ Bit manager ∧ Bit automated ∧ Bit backup ∧ Bit directive ∧ Bit clear ∧
        Bit alternatives
      Returned mod env store 14 [id, waived, manager, automated, backup, directive, clear,
        alternatives]
        [id, verdict V (Waiver (Holds waived) (Holds manager) (Holds automated) (Holds backup)
            (Holds directive) (Holds clear) (Holds alternatives))]) ∧
    (∀ id inEffect lost reverted,
      let V := Bit inEffect ∧ Bit lost ∧ Bit reverted
      Returned mod env store 15 [id, inEffect, lost, reverted]
        [id, verdict V (Reversion (Holds inEffect) (Holds lost) (Holds reverted))]) ∧
    (∀ id covered participated planned briefed contained,
      let V := Bit covered ∧ Bit participated ∧ Bit planned ∧ Bit briefed ∧ Bit contained
      Returned mod env store 16 [id, covered, participated, planned, briefed, contained]
        [id, verdict V (Participation (Holds covered) (Holds participated)),
          verdict V (Briefing (Holds planned) (Holds briefed)),
          verdict V (Contained (Holds planned) (Holds contained))]) ∧
    (∀ id applies airports standards within relocated,
      let V := Bit applies ∧ Bit airports ∧ Bit standards ∧ Bit within ∧ Bit relocated
      Returned mod env store 17 [id, applies, airports, standards, within, relocated]
        [id, verdict V (ZoneCoordination (Holds applies) (Holds airports) (Holds standards)),
          verdict V (HoldLines (Holds applies) (Holds within) (Holds relocated))]) ∧
    (∀ id requested participates center annual triggers notices atcTrigger submitted,
      let V := Bit requested ∧ Bit participates ∧ Bit center ∧ Bit annual ∧ Bit triggers ∧
        Bit notices ∧ Bit atcTrigger ∧ Bit submitted
      Returned mod env store 18 [id, requested, participates, center, annual, triggers, notices,
        atcTrigger, submitted]
        [id, verdict V (ManagerParticipation (Holds requested) (Holds participates)),
          verdict V (CenterParticipation (Holds requested) (Holds center)),
          verdict V (Review (Holds requested) (Holds annual)),
          verdict V (PlanContent (Holds requested) (Holds triggers) (Holds notices)),
          verdict V (Approval (Holds requested) (Holds atcTrigger) (Holds submitted))]) ∧
    (∀ id requested strategies feedback,
      let V := Bit requested ∧ Bit strategies ∧ Bit feedback
      Returned mod env store 19 [id, requested, strategies, feedback]
        [id, verdict V (Strategies (Holds requested) (Holds strategies)),
          verdict V (Feedback (Holds requested) (Holds feedback))]) ∧
    (∀ id requested kind delivered operations icing queue,
      let V := Bit requested ∧ Within kind 1 2 ∧ Bit delivered ∧ Bit operations ∧ Bit icing ∧
        Bit queue
      Returned mod env store 20 [id, requested, kind, delivered, operations, icing, queue]
        [id, verdict V (Training (Holds requested) (Holds delivered) (Holds operations) (Holds
            icing) (Holds queue))]) ∧
    (∀ id requested event coordinated forwarded imbalance adjusted,
      let V := Bit requested ∧ Within event 1 3 ∧ Bit coordinated ∧ Bit forwarded ∧ Bit imbalance ∧
        Bit adjusted
      Returned mod env store 21 [id, requested, event, coordinated, forwarded, imbalance, adjusted]
        [id, verdict V (EventCoordination (Holds requested) (Holds coordinated)),
          verdict V (EventForwarding (Holds requested) (Holds forwarded)),
          verdict V (Balance (Holds requested) (Holds imbalance) (Holds adjusted))]) ∧
    (∀ id requested edct compliant treated stopped released believes notified,
      let V := Bit requested ∧ Bit edct ∧ Bit compliant ∧ Bit treated ∧ Bit stopped ∧ Bit released ∧
        Bit believes ∧ Bit notified
      Returned mod env store 22 [id, requested, edct, compliant, treated, stopped, released,
        believes, notified]
        [id, verdict V (DepartureTime (Holds requested) (Holds edct) (Holds compliant)),
          verdict V (Release (Holds requested) (Holds treated) (Holds stopped) (Holds released)),
          verdict V (Notification (Holds requested) (Holds believes) (Holds notified))]) ∧
    (∀ id requested reduced allocated automatic,
      let V := Bit requested ∧ Bit reduced ∧ Bit allocated ∧ Bit automatic
      Returned mod env store 23 [id, requested, reduced, allocated, automatic]
        [id, verdict V (Allocation (Holds requested) (Holds reduced) (Holds allocated)),
          verdict V (NoExemption (Holds automatic))]) ∧
    (∀ id covered developed requested gateInPlan gateHeld,
      let V := Bit covered ∧ Bit developed ∧ Bit requested ∧ Bit gateInPlan ∧ Bit gateHeld
      Returned mod env store 24 [id, covered, developed, requested, gateInPlan, gateHeld]
        [id, verdict V (PlanAdvice (Holds covered) (Holds developed)),
          verdict V (GateHold (Holds requested) (Holds gateInPlan) (Holds gateHeld))])

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun id covered coordinated issued => ?_, fun id selector delegation affected coordinated
    competing windFirst compliant => ?_, fun id item known considered => ?_, fun id actor => ?_, fun
    id party authority responsibility procedures checklist named aids mandatory => ?_, fun id item
    relevant included => ?_, fun id airport runway number action airport' runway' number' action' =>
    ?_, fun id waived manager automated backup directive clear alternatives => ?_, fun id inEffect
    lost reverted => ?_, fun id covered participated planned briefed contained => ?_, fun id applies
    airports standards within relocated => ?_, fun id requested participates center annual triggers
    notices atcTrigger submitted => ?_, fun id requested strategies feedback => ?_, fun id requested
    kind delivered operations icing queue => ?_, fun id requested event coordinated forwarded
    imbalance adjusted => ?_, fun id requested edct compliant treated stopped released believes
    notified => ?_, fun id requested reduced allocated automatic => ?_, fun id covered developed
    requested gateInPlan gateHeld => ?_⟩
  · have h := call_nonvisibility env store id covered coordinated issued
    rwa [nonvisibility_spec] at h
  · have h := call_selection env store id selector delegation affected coordinated competing
      windFirst compliant
    rwa [selection_spec] at h
  · have h := call_factor env store id item known considered
    rwa [factor_spec] at h
  · have h := call_authority env store id actor
    rwa [authority_spec] at h
  · have h := call_opening env store id party authority responsibility procedures checklist named
      aids mandatory
    rwa [opening_spec] at h
  · have h := call_suggestion env store id item relevant included
    rwa [suggestion_spec] at h
  · have h := call_report env store id airport runway number action airport' runway' number' action'
    rwa [report_spec] at h
  · have h := call_waiver env store id waived manager automated backup directive clear alternatives
    rwa [waiver_spec] at h
  · have h := call_reversion env store id inEffect lost reverted
    rwa [reversion_spec] at h
  · have h := call_smgcs env store id covered participated planned briefed contained
    rwa [smgcs_spec] at h
  · have h := call_pofz env store id applies airports standards within relocated
    rwa [pofz_spec] at h
  · have h := call_deicePlan env store id requested participates center annual triggers notices
      atcTrigger submitted
    rwa [deicePlan_spec] at h
  · have h := call_deiceContent env store id requested strategies feedback
    rwa [deiceContent_spec] at h
  · have h := call_deiceTraining env store id requested kind delivered operations icing queue
    rwa [deiceTraining_spec] at h
  · have h := call_deiceEvent env store id requested event coordinated forwarded imbalance adjusted
    rwa [deiceEvent_spec] at h
  · have h := call_deiceRelease env store id requested edct compliant treated stopped released
      believes notified
    rwa [deiceRelease_spec] at h
  · have h := call_deiceCapacity env store id requested reduced allocated automatic
    rwa [deiceCapacity_spec] at h
  · have h := call_deiceAdvice env store id covered developed requested gateInPlan gateHeld
    rwa [deiceAdvice_spec] at h

/-! Findings over several calls. -/

/-- The readiness of a change: the `report` call and the `authority` call for the actor that the
report names both return 1 exactly when every action and actor word is in range and the report
names the target change and an authorized actor.  The host retains the previous restrictions when
either returns another code. -/
theorem ready_calls (env : HostEnv Unit) (store : Store Unit) (id id' airport runway number
    action airport' runway' number' action' actor : UInt64) :
    ∃ c₁ c₂, Returned compiled.module env store 13
        [id, airport, runway, number, action, airport', runway', number', action'] [id, c₁] ∧
      Returned compiled.module env store 10 [id', actor] [id', c₂] ∧
      (c₁ = 1 ∧ c₂ = 1 ↔
        (Within action 1 2 ∧ Within action' 1 2 ∧ Within actor 0 5) ∧
          Ready ⟨airport.toNat, runway.toNat, number.toNat, action.toNat⟩
            ⟨airport'.toNat, runway'.toNat, number'.toNat, action'.toNat⟩ actor.toNat) :=
  ⟨_, _, call_report env store id airport runway number action airport' runway' number' action',
    call_authority env store id' actor,
    ready_iff id id' airport runway number action airport' runway' number' action' actor⟩

/-- The consideration of the known safety factors: for any list of `factor` calls, each with its
identity word, one per item or per other relevant factor, the calls return codes that are all 1
exactly when every item word is in range, every other word is Boolean, and every known factor was
considered. -/
theorem factors_calls (env : HostEnv Unit) (store : Store Unit)
    (l : List (UInt64 × UInt64 × UInt64 × UInt64)) :
    ∃ code : UInt64 × UInt64 × UInt64 × UInt64 → UInt64,
      (∀ x ∈ l, Returned compiled.module env store 9 [x.1, x.2.1, x.2.2.1, x.2.2.2]
        [x.1, code x]) ∧
      ((∀ x ∈ l, code x = 1) ↔
        ∀ x ∈ l, (Within x.2.1 1 7 ∧ Bit x.2.2.1 ∧ Bit x.2.2.2) ∧
          Factor (Holds x.2.2.1) (Holds x.2.2.2)) :=
  ⟨fun x => (factor x.1 x.2.1 x.2.2.1 x.2.2.2).a,
    fun x _ => call_factor env store x.1 x.2.1 x.2.2.1 x.2.2.2, factors_iff l⟩

/-! The interface. -/

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "nonvisibility", 7), (0, "selection", 8),
    (0, "factor", 9), (0, "authority", 10), (0, "opening", 11), (0, "suggestion", 12),
    (0, "report", 13), (0, "waiver", 14), (0, "reversion", 15), (0, "smgcs", 16), (0, "pofz", 17),
    (0, "deicePlan", 18), (0, "deiceContent", 19), (0, "deiceTraining", 20), (0, "deiceEvent", 21),
    (0, "deiceRelease", 22), (0, "deiceCapacity", 23), (0, "deiceAdvice", 24), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

/-- Each export's index, number of argument words, and number of result words. -/
def shapes : List (Nat × Nat × Nat) :=
  [(7, 4, 3), (8, 8, 5), (9, 4, 2), (10, 2, 2), (11, 9, 4), (12, 4, 2), (13, 9, 2), (14, 8, 2),
    (15, 4, 2), (16, 6, 4), (17, 6, 3), (18, 9, 6), (19, 4, 3), (20, 7, 2), (21, 7, 4), (22, 9, 4),
    (23, 5, 3), (24, 6, 3)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    (∀ e ∈ inventory, e.1 = 0 → mod.findExport e.2.1 = some e.2.2) ∧
    mod.imports = [] ∧
    (∀ s ∈ shapes, (Wasm.Encoding.Spec.Validity.functionTypes mod)[s.1]? =
      some ⟨List.replicate s.2.1 .i64, List.replicate s.2.2 .i64⟩) ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! Compiled examples. -/

/-- Calls of the compiled module.  The tower supervisor (selector 1) selects the active runway,
and the selection is met, while the same position as an issuing authority (actor 3) fails and
airport management (actor 1) is met.  A report for airport 10, runway 4, change 7, action open
fails with the claimed runway 5 and is met when exact.  Under an operator's request, during a
ground stop the release finding of a treated aircraft is met without a release, and an operator's
missed departure clearance time fails its own finding.  A relevant suggestion left out returns
the recommendation code 2.  A word 2 in a Boolean position that is irrelevant at the other words
and an action word 3 are malformed (code 0).  For a covered area, coordination without a letter
to airmen fails only the letter finding, and under a deicing request a coordinated start that
the center's traffic management unit did not forward fails only the forwarding finding. -/
theorem examples (env : HostEnv Unit) (store : Store Unit) :
    Returned compiled.module env store 8 [101, 1, 0, 1, 1, 1, 1, 1] [101, 1, 1, 1, 1] ∧
    Returned compiled.module env store 10 [102, 3] [102, 2] ∧
    Returned compiled.module env store 10 [103, 1] [103, 1] ∧
    Returned compiled.module env store 13 [104, 10, 4, 7, 1, 10, 5, 7, 1] [104, 2] ∧
    Returned compiled.module env store 13 [105, 10, 4, 7, 1, 10, 4, 7, 1] [105, 1] ∧
    Returned compiled.module env store 22 [106, 1, 1, 0, 1, 1, 0, 0, 0] [106, 2, 1, 1] ∧
    Returned compiled.module env store 12 [107, 6, 1, 0] [107, 2] ∧
    Returned compiled.module env store 18 [108, 0, 0, 0, 0, 0, 0, 0, 2] [108, 0, 0, 0, 0, 0] ∧
    Returned compiled.module env store 13 [109, 10, 4, 7, 1, 10, 4, 7, 3] [109, 0] ∧
    Returned compiled.module env store 7 [110, 1, 1, 0] [110, 1, 2] ∧
    Returned compiled.module env store 21 [111, 1, 2, 1, 0, 0, 0] [111, 1, 2, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact call_selection env store 101 1 0 1 1 1 1 1
  · exact call_authority env store 102 3
  · exact call_authority env store 103 1
  · exact call_report env store 104 10 4 7 1 10 5 7 1
  · exact call_report env store 105 10 4 7 1 10 4 7 1
  · exact call_deiceRelease env store 106 1 1 0 1 1 0 0 0
  · exact call_suggestion env store 107 6 1 0
  · exact call_deicePlan env store 108 0 0 0 0 0 0 0 2
  · exact call_report env store 109 10 4 7 1 10 4 7 3
  · exact call_nonvisibility env store 110 1 1 0
  · exact call_deiceEvent env store 111 1 2 1 0 0 0

#print axioms behavior
#print axioms ready_calls
#print axioms factors_calls
#print axioms interface
#print axioms examples

end Demos.ATC.FacilityPlan
