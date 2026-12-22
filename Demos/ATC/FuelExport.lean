module

public import Demos.ATC.FuelVerified
public import Demos.ATC.FuelRoster
public import Verified.Call

@[expose] public section

/-! The exports of `atcFuel.wasm`: `program` (function 8), `interval` (15), `record` (17),
`supervisor` (25), and `incident` (27), with the words of `Demos/ATC/Fuel.lean`.  Every call keeps
the store.  `interval` and `supervisor` take a state that one call returns and the next call of
the same fold reads: the chain state of one recurring duty of one actor, and the completion
finding of one agent's designated supervisors.  Every call of one fold uses the same time of
evaluation, and at each time of evaluation the host replays the fold from its initial words (the
duty's start with 1 and 0, or 4) over every interval of the duty or every designated supervisor of
the agent.  A state returned for one time does not carry to another.

The theorems carry no premise on the host.  The host's obligations are those that the module
documentation of `Demos/ATC/FuelSpec.lean` lists: the program facts and evidence; for each
recurring duty and actor every interval in order with its start, the caller's deadline, and the
evidence of its action; the last time each record must be kept; each supervisor's start of
duties, 90-day limit, enrollment, and completion; each incident's exception, deadlines,
correctability, and actions; and the time of evaluation.  Each call returns the specification's
findings for the words of a canonical row, and its malformed result for any other words. -/

namespace Demos.ATC.Fuel

open Wasm LeanExe.Pipeline

def results2 (out : UInt64 × UInt64) : List Value := [out.1, out.2].map Value.i64

/-- Every run of `program` on the 19 argument words returns `out` and keeps the store. -/
def ProgramReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (ws : List UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 8 store (ws.map Value.i64).reverse fun final vs =>
    final = store ∧ vs = (results2 out).reverse

theorem program_call (env : HostEnv Unit) (store : Store Unit)
    (f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 : UInt64) :
    ProgramReturned compiled.module env store
      [f, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
      (program f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17) := by
  have h := compiled.program.pure env store
    (f, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every 19 words of `program`: words that are the words of no canonical program give 0 and 0,
and the words of a canonical program give its findings word and its summary word, which is not
0. -/
def ProgramBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
    (f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 : UInt64),
    ∃ out, ProgramReturned mod env store
        [f, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17] out ∧
      ((¬ ∃ p : Program, p.Canonical ∧ p.words =
        [f, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]) →
        out = (0, 0)) ∧
      ∀ p : Program, p.Canonical →
        p.words = [f, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16,
          e17] → out = (p.findings, p.summary) ∧ out.2 ≠ 0

theorem program_behavior : ProgramBehavior compiled.module := by
  intro env store f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  refine ⟨_, program_call env store f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16
    e17, program_malformed, fun p hp e => ?_⟩
  simp only [Program.words, List.cons.injEq, and_true] at e
  obtain ⟨rf, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩ := e
  subst rf r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17
  rw [show program p.facts.bits p.cargo.procedures.code p.cargo.personnel.code
      p.cargo.assurance.code p.cargo.storage.code p.standards.authorized.code
      p.standards.facilities.code p.standards.procedures.code p.standards.training.code
      p.standards.bonding.code p.standards.publicProtection.code p.standards.storageAccess.code
      p.standards.farms.code p.standards.mobile.code p.standards.fuelerTraining.code
      p.standards.fireCode.code p.agents.holder.code p.agents.others.code
      p.agents.surveillance.code = p.call from rfl, program_row p hp]
  exact ⟨rfl, summary_ne_zero p⟩

/-- Every run of `interval` (function 15) on the ten argument words returns `out` and keeps the
store. -/
def IntervalReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (e k w kind start deadline status time trainer now : UInt64)
    (out : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  Runs false env mod 15 store
    ([e, k, w, kind, start, deadline, status, time, trainer, now].map Value.i64).reverse
    fun final vs => final = store ∧
      vs = ([out.1, out.2.1, out.2.2.1, out.2.2.2.1, out.2.2.2.2].map Value.i64).reverse

theorem interval_call (env : HostEnv Unit) (store : Store Unit)
    (e k w kind start deadline status time trainer now : UInt64) :
    IntervalReturned compiled.module env store e k w kind start deadline status time trainer now
      (interval e k w kind start deadline status time trainer now) := by
  have h := compiled.interval.pure env store
    (e, k, w, kind, start, deadline, status, time, trainer, now)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- The results of an interval from a chain state: the next state's words, the interval's
finding, and the trainer finding. -/
def Interval.results (i : Interval) (c : Chain) (now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  ((c.step i now).words.1, (c.step i now).words.2.1, (c.step i now).words.2.2,
    (i.finding c now).code, i.trainerFinding.code)

/-- Every ten words of `interval`: words that are not those of a canonical chain state and a
canonical interval give the invalid state and findings 7, and the words of a canonical chain
state and interval give the next state's words and the findings. -/
def IntervalBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit)
    (e k w kind start deadline status time trainer now : UInt64),
    ∃ out, IntervalReturned mod env store e k w kind start deadline status time trainer now out ∧
      ((¬ ∃ (i : Interval) (c : Chain), i.Canonical now ∧ c.Canonical ∧ c.words = (e, k, w) ∧
        i.words = [kind, start, deadline, status, time, trainer]) → out = (0, 0, 7, 7, 7)) ∧
      ∀ (i : Interval) (c : Chain), i.Canonical now → c.Canonical → c.words = (e, k, w) →
        i.words = [kind, start, deadline, status, time, trainer] → out = i.results c now

theorem interval_behavior : IntervalBehavior compiled.module := by
  intro env store e k w kind start deadline status time trainer now
  refine ⟨_, interval_call env store e k w kind start deadline status time trainer now,
    interval_malformed, fun i c hi hc hcw hiw => ?_⟩
  simp only [Interval.words, List.cons.injEq, and_true] at hiw
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hiw
  subst r1 r2 r3 r4 r5 r6
  have he : e = c.words.1 := by rw [hcw]
  have hk : k = c.words.2.1 := by rw [hcw]
  have hw : w = c.words.2.2 := by rw [hcw]
  subst he hk hw
  exact interval_row i c now hi hc

/-- The results of a list of intervals from a chain state. -/
def Chain.outputs (c : Chain) (now : UInt64) : List Interval →
    List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
  | [] => []
  | i :: is => i.results c now :: (c.step i now).outputs now is

/-- A host passes the state words that one call returns to the actor's next call. -/
def ChainCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (now : UInt64) :
    Chain → List Interval → Prop
  | _, [] => True
  | c, i :: is =>
    IntervalReturned mod env store c.words.1 c.words.2.1 c.words.2.2 i.duty.code i.start
      i.deadline i.act.status i.act.time i.trainer.code now (i.results c now) ∧
      ChainCalls mod env store now (c.step i now) is

/-- Every recurring duty of one actor through the module's calls at one time of evaluation: from
the words of a canonical chain state, each call on a canonical interval returns the words of the
specification's next state and the interval's findings, so that the state after the last call is
the words of `c.run is now`.  A breach stays in the state (`breach_persists`). -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (now : UInt64) (c : Chain) (is : List Interval),
    c.Canonical → (∀ i ∈ is, i.Canonical now) → ChainCalls mod env store now c is

theorem series_calls : Series compiled.module := by
  intro env store now c is hc his
  induction is generalizing c with
  | nil => trivial
  | cons i is ih =>
    refine ⟨?_, ih _ (step_canonical c i now hc) fun j m => his j (.tail _ m)⟩
    have e := interval_call env store c.words.1 c.words.2.1 c.words.2.2 i.duty.code i.start
      i.deadline i.act.status i.act.time i.trainer.code now
    rw [show interval c.words.1 c.words.2.1 c.words.2.2 i.duty.code i.start i.deadline
        i.act.status i.act.time i.trainer.code now = i.call c now from rfl,
      interval_row i c now (his i (.head _)) hc] at e
    exact e

/-- Every run of `record` returns `out` and keeps the store. -/
def RecordReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (kind keep status time now out : UInt64) : Prop :=
  Runs false env mod 17 store ([kind, keep, status, time, now].map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 out]

theorem record_call (env : HostEnv Unit) (store : Store Unit)
    (kind keep status time now : UInt64) :
    RecordReturned compiled.module env store kind keep status time now
      (record kind keep status time now) := by
  have h := compiled.record.pure env store (kind, keep, status, time, now)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every five words of `record`: 7 for words that are those of no canonical record, and the
record's finding otherwise. -/
def RecordBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (kind keep status time now : UInt64),
    ∃ out, RecordReturned mod env store kind keep status time now out ∧
      ((¬ ∃ r : Record, r.Canonical now ∧ r.words = [kind, keep, status, time]) → out = 7) ∧
      ∀ r : Record, r.Canonical now → r.words = [kind, keep, status, time] →
        out = (r.finding now).code

theorem record_behavior : RecordBehavior compiled.module := by
  intro env store kind keep status time now
  refine ⟨_, record_call env store kind keep status time now, record_malformed,
    fun r hr e => ?_⟩
  simp only [Record.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4⟩ := e
  subst r1 r2 r3 r4
  exact record_row r now hr

/-- Every run of `supervisor` returns `out` and keeps the store. -/
def SupervisorReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (acc start ninety enrolled status time now : UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 25 store
    ([acc, start, ninety, enrolled, status, time, now].map Value.i64).reverse
    fun final vs => final = store ∧ vs = (results2 out).reverse

theorem supervisor_call (env : HostEnv Unit) (store : Store Unit)
    (acc start ninety enrolled status time now : UInt64) :
    SupervisorReturned compiled.module env store acc start ninety enrolled status time now
      (supervisor acc start ninety enrolled status time now) := by
  have h := compiled.supervisor.pure env store (acc, start, ninety, enrolled, status, time, now)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every seven words of `supervisor`: 7 and 7 for words that are not those of a completion
finding and a canonical supervisor, and the provision finding and the next completion finding
otherwise. -/
def SupervisorBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (acc start ninety enrolled status time now : UInt64),
    ∃ out, SupervisorReturned mod env store acc start ninety enrolled status time now out ∧
      ((¬ ∃ (s : Supervisor) (a : Finding), a.Completion ∧ s.Canonical now ∧ a.code = acc ∧
        s.words = [start, ninety, enrolled, status, time]) → out = (7, 7)) ∧
      ∀ (s : Supervisor) (a : Finding), a.Completion → s.Canonical now → a.code = acc →
        s.words = [start, ninety, enrolled, status, time] →
          out = ((s.provision now).code, (a.better (s.completion now)).code)

theorem supervisor_behavior : SupervisorBehavior compiled.module := by
  intro env store acc start ninety enrolled status time now
  refine ⟨_, supervisor_call env store acc start ninety enrolled status time now,
    supervisor_malformed, fun s a ha hs hac e => ?_⟩
  simp only [Supervisor.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5⟩ := e
  subst r1 r2 r3 r4 r5 hac
  exact supervisor_row s a now ha hs

/-- A host passes the completion finding that one supervisor's call returns to the agent's next
supervisor, starting from 4. -/
def SupervisorCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (now : UInt64) : Finding → List Supervisor → Prop
  | _, [] => True
  | a, s :: ss =>
    SupervisorReturned mod env store a.code s.start s.ninety s.enrolled.code s.act.status
      s.act.time now ((s.provision now).code, (a.better (s.completion now)).code) ∧
      SupervisorCalls mod env store now (a.better (s.completion now)) ss

theorem completion_values (s : Supervisor) (now : UInt64) : (s.completion now).Completion := by
  unfold Supervisor.completion Finding.Completion
  cases s.act with
  | outstanding =>
    dsimp only
    by_cases b : s.start < now ∧ now ≤ s.ninety
    · rw [ite_eq_left b]
      cases s.enrolled <;> simp [Evidence.enrolled]
    · rw [ite_eq_right b]
      simp
  | _ => simp

theorem better_completion (a : Finding) (s : Supervisor) (now : UInt64) (ha : a.Completion) :
    (a.better (s.completion now)).Completion := by
  unfold Finding.better
  split
  · exact completion_values s now
  · exact ha

/-- Every agent's designated supervisors through the module's calls, from the completion finding
`failed`: each call returns the supervisor's provision finding and the completion finding of the
supervisors so far, and the last is the specification's `completion`. -/
def Supervisors (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (now : UInt64) (ss : List Supervisor),
    (∀ s ∈ ss, s.Canonical now) → SupervisorCalls mod env store now .failed ss

theorem supervisors_calls : Supervisors compiled.module := by
  intro env store now ss hss
  suffices h : ∀ a, a.Completion → SupervisorCalls compiled.module env store now a ss from
    h .failed (by unfold Finding.Completion; decide)
  intro a ha
  induction ss generalizing a with
  | nil => trivial
  | cons s ss ih =>
    refine ⟨?_, ih (fun t m => hss t (.tail _ m)) _ (better_completion a s now ha)⟩
    have e := supervisor_call env store a.code s.start s.ninety s.enrolled.code s.act.status
      s.act.time now
    rw [show supervisor a.code s.start s.ninety s.enrolled.code s.act.status s.act.time now =
        s.call a now from rfl, supervisor_row s a now ha (hss s (.head _))] at e
    exact e

/-- The host keeps two flags alongside the returned word of each supervisor.  A pending
provision after duties began witnesses enrollment within the permitted interval. -/
theorem roster_calls (env : HostEnv Unit) (store : Store Unit)
    (ss : List Supervisor) (now : UInt64) (valid : ∀ s ∈ ss, s.Canonical now) :
    SupervisorCalls compiled.module env store now .failed ss ∧
    (Roster.result ss now = 1 ↔ ∃ s ∈ ss, ∃ t, s.act = .done t) ∧
    (Roster.result ss now = 3 ↔ Roster.EnrolledOnly ss now) ∧
    (¬ Roster.EnrolledOnly ss now → Roster.result ss now = (completion ss now).code) :=
  ⟨supervisors_calls env store now ss valid, Roster.exact_result ss now valid⟩

/-- Every run of `incident` returns `out` and keeps the store. -/
def IncidentReturned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (x c cd cs ct nd ns nt now : UInt64) (out : UInt64 × UInt64) : Prop :=
  Runs false env mod 27 store ([x, c, cd, cs, ct, nd, ns, nt, now].map Value.i64).reverse
    fun final vs => final = store ∧ vs = (results2 out).reverse

theorem incident_call (env : HostEnv Unit) (store : Store Unit)
    (x c cd cs ct nd ns nt now : UInt64) :
    IncidentReturned compiled.module env store x c cd cs ct nd ns nt now
      (incident x c cd cs ct nd ns nt now) := by
  have h := compiled.incident.pure env store (x, c, cd, cs, ct, nd, ns, nt, now)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-- Every nine words of `incident`: 7 and 7 for words that are those of no canonical incident,
and the corrective finding and the notice finding otherwise. -/
def IncidentBehavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (x c cd cs ct nd ns nt now : UInt64),
    ∃ out, IncidentReturned mod env store x c cd cs ct nd ns nt now out ∧
      ((¬ ∃ g : Incident, g.Canonical now ∧ g.words = [x, c, cd, cs, ct, nd, ns, nt]) →
        out = (7, 7)) ∧
      ∀ g : Incident, g.Canonical now → g.words = [x, c, cd, cs, ct, nd, ns, nt] →
        out = ((g.correctiveFinding now).code, (g.noticeFinding now).code)

theorem incident_behavior : IncidentBehavior compiled.module := by
  intro env store x c cd cs ct nd ns nt now
  refine ⟨_, incident_call env store x c cd cs ct nd ns nt now, incident_malformed,
    fun g hg e => ?_⟩
  simp only [Incident.words, List.cons.injEq, and_true] at e
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := e
  subst r1 r2 r3 r4 r5 r6 r7 r8
  exact incident_row g now hg

/-- The behavior of every export. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ProgramBehavior mod ∧ IntervalBehavior mod ∧ RecordBehavior mod ∧ SupervisorBehavior mod ∧
    IncidentBehavior mod

theorem behavior : Behavior compiled.module :=
  ⟨program_behavior, interval_behavior, record_behavior, supervisor_behavior, incident_behavior⟩

/-- A holder that handles regulated cargo and fuel and acts as a fueling agent beside other
agents, with every program item met. -/
def allYes : Program :=
  ⟨⟨true, true, true, true⟩, ⟨.yes, .yes, .yes, .yes⟩,
    ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩, ⟨.yes, .yes, .yes⟩⟩

/-- Agent B's inspections: the first on day 95 after its deadline of day 89, the second in time,
and the third interval open on day 250. -/
def inspectionsB : List Interval :=
  [⟨.inspection, 0, 89, .done 95, .unknown⟩, ⟨.inspection, 95, 185, .done 150, .unknown⟩,
    ⟨.inspection, 150, 260, .outstanding, .unknown⟩]

/-- Nonvacuous runs through the module's calls, each on the words of a canonical typed value: the
program `allYes`; agent B's inspections, whose late first inspection keeps the failed state
through an inspection in time and an open interval; an inspection record held on its last day; a
supervisor enrolled when duties began on day 100, giving a pending provision and the completion
finding enrolled only on day 150; and an incident that cannot be corrected within a reasonable
time, with the corrective action required in time and the notice outstanding after its
deadline. -/
theorem nonvacuous_runs (env : HostEnv Unit) (store : Store Unit) :
    allYes.Canonical ∧ ProgramReturned compiled.module env store allYes.words
        (allYes.findings, allYes.summary) ∧
      (allYes.findings, allYes.summary) = (2573485501354569, 8) ∧
      (∀ i ∈ inspectionsB, i.Canonical 250) ∧ ChainCalls compiled.module env store 250
        ⟨some 0, none⟩ inspectionsB ∧
      (⟨some 0, none⟩ : Chain).outputs 250 inspectionsB =
        [(95, 1, 4, 4, 0), (150, 1, 4, 1, 0), (0, 0, 4, 2, 0)] ∧
      (Chain.run ⟨some 0, none⟩ inspectionsB 250).worst = some .failed ∧
      (⟨.inspection, 444, .held⟩ : Record).Canonical 444 ∧
      (⟨.inspection, 444, .held⟩ : Record).words = [1, 444, 1, 0] ∧
      RecordReturned compiled.module env store 1 444 1 0 444 2 ∧
      (⟨.inspection, 444, .held⟩ : Record).finding 444 = .pending ∧
      (⟨100, 189, .yes, .outstanding⟩ : Supervisor).Canonical 150 ∧
      (⟨100, 189, .yes, .outstanding⟩ : Supervisor).words = [100, 189, 1, 1, 0] ∧
      SupervisorReturned compiled.module env store 4 100 189 1 1 0 150 (2, 3) ∧
      (⟨100, 189, .yes, .outstanding⟩ : Supervisor).provision 150 = .pending ∧
      completion [⟨100, 189, .yes, .outstanding⟩] 150 = .enrolledOnly ∧
      (⟨false, ⟨120, .done 110⟩, .no, ⟨125, .outstanding⟩⟩ : Incident).Canonical 130 ∧
      (⟨false, ⟨120, .done 110⟩, .no, ⟨125, .outstanding⟩⟩ : Incident).words =
        [0, 2, 120, 2, 110, 125, 1, 0] ∧
      IncidentReturned compiled.module env store 0 2 120 2 110 125 1 0 130 (1, 4) ∧
      (⟨false, ⟨120, .done 110⟩, .no, ⟨125, .outstanding⟩⟩ : Incident).correctiveFinding 130 =
        .met ∧
      (⟨false, ⟨120, .done 110⟩, .no, ⟨125, .outstanding⟩⟩ : Incident).noticeFinding 130 =
        .failed := by
  have pc : allYes.Canonical := ⟨fun _ => rfl, fun _ => rfl, by decide⟩
  have ic : ∀ i ∈ inspectionsB, i.Canonical 250 := by
    intro i m
    simp only [inspectionsB, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact ⟨by decide, (fun t h => by cases h; exact ⟨by decide, by decide⟩), fun _ => rfl⟩
    · exact ⟨by decide, (fun t h => by cases h; exact ⟨by decide, by decide⟩), fun _ => rfl⟩
    · exact ⟨by decide, (fun t h => by cases h), fun _ => rfl⟩
  have chain := series_calls env store 250 ⟨some 0, none⟩ inspectionsB
    (fun f h => by cases h) ic
  have p1 := program_call env store 15 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1
  have r1 := record_call env store 1 444 1 0 444
  have r2 := supervisor_call env store 4 100 189 1 1 0 150
  have r3 := incident_call env store 0 2 120 2 110 125 1 0 130
  have v1 : program 15 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 = (allYes.findings, allYes.summary) :=
    program_row allYes pc
  have v2 : record 1 444 1 0 444 = 2 := by decide +kernel
  have v3 : supervisor 4 100 189 1 1 0 150 = (2, 3) := by decide +kernel
  have v4 : incident 0 2 120 2 110 125 1 0 130 = (1, 4) := by decide +kernel
  rw [v1] at p1
  rw [v2] at r1
  rw [v3] at r2
  rw [v4] at r3
  refine ⟨pc, p1, (by decide +kernel), ic, chain, (by decide +kernel), (by decide +kernel),
    (fun t h => by cases h), rfl, r1, rfl,
    ⟨(by decide), (fun t h => by cases h)⟩, rfl, r2,
    (by decide +kernel), (by decide +kernel),
    ⟨(fun t h => by cases h; decide), (fun t h => by cases h), (fun h => by cases h),
      (fun h => by cases h)⟩, rfl, r3, (by decide +kernel), (by decide +kernel)⟩

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "program", 8), (0, "interval", 15), (0, "record", 17),
    (0, "supervisor", 25), (0, "incident", 27), (3, "allocCount", 2), (3, "freeCount", 3),
    (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "program" = some 8 ∧ mod.findExport "interval" = some 15 ∧
    mod.findExport "record" = some 17 ∧ mod.findExport "supervisor" = some 25 ∧
    mod.findExport "incident" = some 27 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 19 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[15]? =
      some ⟨List.replicate 10 .i64, List.replicate 5 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[17]? =
      some ⟨List.replicate 5 .i64, [.i64]⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[25]? =
      some ⟨List.replicate 7 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[27]? =
      some ⟨List.replicate 9 .i64, List.replicate 2 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

#print axioms program_behavior
#print axioms interval_behavior
#print axioms series_calls
#print axioms record_behavior
#print axioms supervisor_behavior
#print axioms supervisors_calls
#print axioms roster_calls
#print axioms incident_behavior
#print axioms nonvacuous_runs
#print axioms interface

end Demos.ATC.Fuel
