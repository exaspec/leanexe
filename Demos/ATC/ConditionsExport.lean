module

public import Demos.ATC.ConditionsVerified
public import Demos.ATC.ConditionsHost
public import Verified.Call

@[expose] public section

/-! The exports of `atcConditions.wasm`.  Every export takes an identity word first and returns
it first, so that the host can match each reply to its call, and every export but `decision`
returns a code word next.  Words are listed in host order, and a structure's words follow its
fields.

| Export | Index | Arguments | Results |
|---|---|---|---|
| `condition` | 5 | id, tag, condition (4), version | id, code, condition (4), disturb |
| `report` | 7 | id, condition (4), row (10), report (6) | id, code, row (10) |
| `disturb` | 8 | id, row (10) | id, code, row (10) |
| `status` | 16 | id, condition (4), row (10), time | id, code, status |
| `notice` | 19 | id, notice (6), authoritative, military, tag | id, code, notice (6), dues (4) |
| `advisory` | 22 | id, advisory (3), deadline, tag, time | id, code, advisory (3), status |
| `pilot` | 25 | id, request (4), disordered, tag | id, code, request (4), flags (5) |
| `decision` | 26 | id, accumulator, status | id, accumulator |

The dues of a notice are the outstanding copy, confirmation, relay, and NOTAM.  The flags of a
request are inform due, deny due, may advise, improper advisory, and own-risk advisory.  Every
call keeps the store.  `Demos.ATC.Conditions.Behavior` states each export on arbitrary words,
and `Demos.ATC.Conditions.Series` states the calls of a host that follows the rules of
`Demos.ATC.Conditions.Host` over any finite list of commands. -/

namespace Demos.ATC.Conditions

open Wasm LeanExe.Pipeline

/-- Every run of function `k` on the words `args`, in host order, returns the words `res` in
host order and keeps the store. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args res : List UInt64) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (res.map Value.i64).reverse

/-- Every run of function `k` returns words that meet `P` and keeps the store. -/
def Answers (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (k : Nat)
    (args : List UInt64) (P : List UInt64 → Prop) : Prop :=
  Runs false env mod k store (args.map Value.i64).reverse
    fun final vs => final = store ∧ ∃ res, vs = (res.map Value.i64).reverse ∧ P res

theorem answers_of {mod : Wasm.Module} {env : HostEnv Unit} {store : Store Unit} {k : Nat}
    {args res : List UInt64} {P : List UInt64 → Prop} (ran : Returned mod env store k args res)
    (hp : P res) : Answers mod env store k args P :=
  ran.mono fun _ _ ⟨hs, hv⟩ => ⟨hs, res, hv, hp⟩

/-! Calls. -/

theorem call_condition (env : HostEnv Unit) (store : Store Unit) (id tag : UInt64)
    (w : CondWords) (v : UInt64) :
    Returned compiled.module env store 5 ([id, tag] ++ w.list ++ [v])
      (condition id tag w v).list := by
  have h := compiled.condition.pure env store (id, tag, w, v)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_report (env : HostEnv Unit) (store : Store Unit) (id : UInt64) (c : CondWords)
    (s : RowWords) (x : ReportWords) :
    Returned compiled.module env store 7 ([id] ++ c.list ++ s.list ++ x.list)
      (report id c s x).list := by
  have h := compiled.report.pure env store (id, c, s, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_disturb (env : HostEnv Unit) (store : Store Unit) (id : UInt64) (s : RowWords) :
    Returned compiled.module env store 8 ([id] ++ s.list) (disturb id s).list := by
  have h := compiled.disturb.pure env store (id, s)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_status (env : HostEnv Unit) (store : Store Unit) (id : UInt64) (c : CondWords)
    (s : RowWords) (t : UInt64) :
    Returned compiled.module env store 16 ([id] ++ c.list ++ s.list ++ [t])
      (status id c s t).list := by
  have h := compiled.status.pure env store (id, c, s, t)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_notice (env : HostEnv Unit) (store : Store Unit) (id : UInt64) (w : NoticeWords)
    (au mi tag : UInt64) :
    Returned compiled.module env store 19 ([id] ++ w.list ++ [au, mi, tag])
      (notice id w au mi tag).list := by
  have h := compiled.notice.pure env store (id, w, au, mi, tag)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_advisory (env : HostEnv Unit) (store : Store Unit) (id : UInt64)
    (w : AdvisoryWords) (deadline tag x : UInt64) :
    Returned compiled.module env store 22 ([id] ++ w.list ++ [deadline, tag, x])
      (advisory id w deadline tag x).list := by
  have h := compiled.advisory.pure env store (id, w, deadline, tag, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_pilot (env : HostEnv Unit) (store : Store Unit) (id : UInt64) (w : PilotWords)
    (d tag : UInt64) :
    Returned compiled.module env store 25 ([id] ++ w.list ++ [d, tag]) (pilot id w d tag).list := by
  have h := compiled.pilot.pure env store (id, w, d, tag)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem call_decision (env : HostEnv Unit) (store : Store Unit) (id acc st : UInt64) :
    Returned compiled.module env store 26 [id, acc, st]
      [(decision id acc st).1, (decision id acc st).2] := by
  have h := compiled.decision.pure env store (id, acc, st)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

/-! Raw words. -/

/-- Each export on arbitrary words.  The id word returns first.  A code of 2 marks an invalid
word: a flag word other than 0 and 1, an outcome word above 2, or a stage word above 7.  A code
of 1 marks a tag outside the export's range.  A nonzero code returns the stored words as
received and zero flags.  For code 0, the decoded new words are the checker's step on the
decoded old words, the new words are valid, and the flags are the checker's on the new words.
`status` returns code 2 and status 0 for invalid words, and `decision` returns 0 for an
accumulator outside 1 to 3 or a status outside 1 to 5. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ id tag (w : CondWords) v, Answers mod env store 5 ([id, tag] ++ w.list ++ [v]) fun res =>
      ∃ r : CondReply, res = r.list ∧ r.id = id ∧
        r.code = (if condValid w = false then 2 else if 1 < tag then 1 else 0) ∧
        (r.code ≠ 0 → r.words = w ∧ r.disturb = 0) ∧
        (r.code = 0 → condValid r.words = true ∧
          (tag = 0 → r.words.state = w.state.change v ∧ r.disturb = ind (v ≤ w.version) ∧
            r.words.ever = (if v ≤ w.version then 1 else w.ever)) ∧
          (tag = 1 → r.words.state = w.state.recover v ∧ r.disturb = 0 ∧
            r.words.ever = w.ever))) ∧
    (∀ id (c : CondWords) (s : RowWords) (x : ReportWords),
      Answers mod env store 7 ([id] ++ c.list ++ s.list ++ x.list) fun res =>
        ∃ r : RowReply, res = r.list ∧ r.id = id ∧
          r.code = (if condValid c = true ∧ rowValid s = true ∧ x.outcome ≤ 2 then 0 else 2) ∧
          (r.code ≠ 0 → r.words = s) ∧
          (r.code = 0 → rowValid r.words = true ∧ r.words.state = s.state.step c.state x.report)) ∧
    (∀ id (s : RowWords), Answers mod env store 8 ([id] ++ s.list) fun res =>
      ∃ r : RowReply, res = r.list ∧ r.id = id ∧ r.code = (if rowValid s = true then 0 else 2) ∧
        (r.code ≠ 0 → r.words = s) ∧
        (r.code = 0 → rowValid r.words = true ∧ r.words.state = s.state.disturb)) ∧
    (∀ id (c : CondWords) (s : RowWords) t,
      Returned mod env store 16 ([id] ++ c.list ++ s.list ++ [t])
        (if condValid c = true ∧ rowValid s = true then [id, 0, (s.state.status c.state t).code]
         else [id, 2, 0])) ∧
    (∀ id (w : NoticeWords) au mi tag,
      Answers mod env store 19 ([id] ++ w.list ++ [au, mi, tag]) fun res =>
        ∃ r : NoticeReply, res = r.list ∧ r.id = id ∧
          r.code = (if noticeValid w = true ∧ isFlag au = true ∧ isFlag mi = true then
            (if 6 < tag then 1 else 0) else 2) ∧
          (r.code ≠ 0 → r.words = w ∧ r.copy = 0 ∧ r.confirm = 0 ∧ r.relay = 0 ∧ r.notam = 0) ∧
          (r.code = 0 → noticeValid r.words = true ∧
            (tag ≤ 5 → r.words.state = w.state.step (noticeStepOf tag)) ∧
            (tag = 6 → r.words = w) ∧
            [r.copy, r.confirm, r.relay, r.notam] =
              duesWords (r.words.state.dues (⟨0, flag au, flag mi⟩ : Notice UInt64)))) ∧
    (∀ id (w : AdvisoryWords) deadline tag x,
      Answers mod env store 22 ([id] ++ w.list ++ [deadline, tag, x]) fun res =>
        ∃ r : AdvisoryReply, res = r.list ∧ r.id = id ∧
          r.code = (if advisoryValid w = true then (if 2 < tag then 1 else 0) else 2) ∧
          (r.code ≠ 0 → r.words = w ∧ r.status = 0) ∧
          (r.code = 0 → advisoryValid r.words = true ∧
            (tag = 0 → r.words.state = w.state.step .opened ∧ r.status = 0) ∧
            (tag = 1 → r.words.state = w.state.step (.issued x) ∧ r.status = 0) ∧
            (tag = 2 → r.words = w ∧ r.status = advisoryCodeOf (w.state.status deadline x)))) ∧
    (∀ id (w : PilotWords) d tag,
      Answers mod env store 25 ([id] ++ w.list ++ [d, tag]) fun res =>
        ∃ r : PilotReply, res = r.list ∧ r.id = id ∧
          r.code = (if pilotValid w = true ∧ isFlag d = true then
            (if 8 < tag then 1 else 0) else 2) ∧
          (r.code ≠ 0 → r.words = w ∧ [r.inform, r.deny, r.may, r.improper, r.ownRisk] =
            [0, 0, 0, 0, 0]) ∧
          (r.code = 0 → pilotValid r.words = true ∧
            (tag ≤ 6 → ∀ c : CondState, c.disordered = flag d →
              r.words.state = w.state.step c (pilotStepOf tag)) ∧
            (tag = 7 → r.words.state = w.state.restart) ∧
            (tag = 8 → r.words = w) ∧
            ∀ c : CondState, c.disordered = flag d →
              [r.inform, r.deny, r.may, r.improper, r.ownRisk] =
                [bit r.words.state.informDue, bit r.words.state.denyDue,
                  bit (r.words.state.mayAdvise c), bit r.words.state.improper,
                  bit r.words.state.ownRisk])) ∧
    (∀ id acc st, Returned mod env store 26 [id, acc, st]
      [id, if 1 ≤ acc ∧ acc ≤ 3 ∧ 1 ≤ st ∧ st ≤ 5 then
        (if acc = 2 ∨ st = 2 then 2 else if acc = 3 ∨ st ≠ 1 then 3 else 1) else 0])

theorem decision_eq (id acc st : UInt64) :
    decision id acc st = (id, if 1 ≤ acc ∧ acc ≤ 3 ∧ 1 ≤ st ∧ st ≤ 5 then
      (if acc = 2 ∨ st = 2 then 2 else if acc = 3 ∨ st ≠ 1 then 3 else 1) else 0) := by
  unfold decision
  split <;> rfl

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun id tag w v => ?_, fun id c s x => ?_, fun id s => ?_, fun id c s t => ?_,
    fun id w au mi tag => ?_, fun id w deadline tag x => ?_, fun id w d tag => ?_,
    fun id acc st => ?_⟩
  · exact answers_of (call_condition env store id tag w v) ⟨_, rfl, condition_raw id tag w v⟩
  · exact answers_of (call_report env store id c s x) ⟨_, rfl, report_raw id c s x⟩
  · exact answers_of (call_disturb env store id s) ⟨_, rfl, disturb_raw id s⟩
  · have call := call_status env store id c s t
    rw [status_raw] at call
    by_cases ok : condValid c = true ∧ rowValid s = true
    · rw [ite_eq_left ok] at call
      rw [ite_eq_left ok]
      exact call
    · rw [ite_eq_right ok] at call
      rw [ite_eq_right ok]
      exact call
  · exact answers_of (call_notice env store id w au mi tag) ⟨_, rfl, notice_raw id w au mi tag⟩
  · exact answers_of (call_advisory env store id w deadline tag x)
      ⟨_, rfl, advisory_raw id w deadline tag x⟩
  · exact answers_of (call_pilot env store id w d tag) ⟨_, rfl, pilot_raw id w d tag⟩
  · have call := call_decision env store id acc st
    rw [decision_eq] at call
    exact call

/-! The host. -/

/-- A host command: the calls of one event, or a query that records no event.  `duties` asks
for a notice's outstanding steps, `advisoryStatus` for an advisory's status at a time,
`pilotStatus` for a request's duties and permission, and `authorize` for the decision on an
authorization at a time. -/
inductive Command where
  | event (e : Event UInt64)
  | duties (n : Notice UInt64)
  | advisoryStatus (a : Advisory UInt64) (t : UInt64)
  | pilotStatus (p : Request UInt64)
  | authorize (a : Authorization UInt64) (t : UInt64)

/-- The condition words that the specification gives the history `h`: the version, 1 while a
recovery for it is due, and 1 while the condition is disordered. -/
def CondMeans (h : List (Event UInt64)) (c : UInt64) (w : CondWords) : Prop :=
  w.version = version h c ∧ w.pending = ind (¬ Recovered h c) ∧
    w.disordered = ind (Disordered h c)

/-- The calls of `decision` over status words, each on the accumulator that the previous call
returned. -/
def Folds (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    UInt64 → List UInt64 → UInt64 → Prop
  | acc, [], out => out = acc
  | acc, st :: rest, out =>
    (∀ i, Returned mod env store 26 [i, acc, st] [i, (decision 0 acc st).2]) ∧
      Folds mod env store (decision 0 acc st).2 rest out

/-- The calls that the host makes for one event on the words `H` after the history `h`, for
every identity word `i` that it passes.  A change calls `condition` with tag 0, then `disturb`
for each stored row of the condition when the reply's last word is 1, and `pilot` with tag 7 for
each stored request bound to the condition.  A recovery calls `condition` with tag 1.  A report
calls `report`.  A query calls `status`.  A notice step, an advisory step, and a pilot step call
`notice`, `advisory`, and `pilot` with the step's tag.  The replies name the words that the host
stores and the specification's answers. -/
def EventCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (H : Host)
    (h : List (Event UInt64)) : Event UInt64 → Prop
  | .change c v =>
    (∀ i, Returned mod env store 5 ([i, 0] ++ (H.cond c).list ++ [v])
      ([i, 0] ++ ((H.apply (.change c v)).cond c).list ++ [ind (v ≤ version h c)])) ∧
    CondMeans (h ++ [.change c v]) c ((H.apply (.change c v)).cond c) ∧
    (∀ σ w, H.rows σ = some w → σ.condition = c → v ≤ version h c →
      ∀ i, Returned mod env store 8 ([i] ++ w.list)
        ([i, 0] ++ ((H.apply (.change c v)).row σ).list)) ∧
    (∀ q w, H.pilots q = some w → q.condition = c →
      ∀ i, Returned mod env store 25
        ([i] ++ w.list ++ [((H.apply (.change c v)).cond c).disordered, 7])
        ([i, 0] ++ ((H.apply (.change c v)).pilot q).list ++
          pilotDuties (h ++ [.change c v]) q))
  | .recover c v =>
    (∀ i, Returned mod env store 5 ([i, 1] ++ (H.cond c).list ++ [v])
      ([i, 0] ++ ((H.apply (.recover c v)).cond c).list ++ [0])) ∧
    CondMeans (h ++ [.recover c v]) c ((H.apply (.recover c v)).cond c)
  | .report ρ r =>
    ∀ i, Returned mod env store 7
      ([i] ++ (H.cond ρ.condition).list ++ (H.row ρ).list ++ (reportWords r).list)
      ([i, 0] ++ ((H.apply (.report ρ r)).row ρ).list)
  | .query ρ t =>
    ∃ st, (∀ st', Holds h ρ t st' ↔ st' = st) ∧
      ∀ i, Returned mod env store 16 ([i] ++ (H.cond ρ.condition).list ++ (H.row ρ).list ++ [t])
        [i, 0, st.code]
  | .notice n s =>
    ∀ i, Returned mod env store 19
      ([i] ++ (H.notice n).list ++ [bit n.authoritative, bit n.military, noticeTag s])
      ([i, 0] ++ ((H.apply (.notice n s)).notice n).list ++ noticeDuties (h ++ [.notice n s]) n)
  | .advisory a s =>
    ∀ i, Returned mod env store 22
      ([i] ++ (H.advisory a).list ++ [a.deadline, (advisoryTag s).1, (advisoryTag s).2])
      ([i, 0] ++ ((H.apply (.advisory a s)).advisory a).list ++ [0])
  | .pilot p s =>
    ∀ i, Returned mod env store 25
      ([i] ++ (H.pilot p).list ++ [(H.cond p.condition).disordered, pilotTag s])
      ([i, 0] ++ ((H.apply (.pilot p s)).pilot p).list ++ pilotDuties (h ++ [.pilot p s]) p)

/-- The calls of a list of commands from the words `H` after the history `h`.  Each event's
calls meet `EventCalls`, and the host then stores `H.apply e`.  `duties` calls `notice` with
tag 6, `advisoryStatus` calls `advisory` with tag 2, `pilotStatus` calls `pilot` with tag 8, and
`authorize` calls `status` for each required row and folds `decision` over the status words
from 1.  At the end the words represent the history of the events. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    Host → List (Event UInt64) → List Command → Prop
  | H, h, [] => H.Represents h
  | H, h, .event e :: rest =>
    EventCalls mod env store H h e ∧ Calls mod env store (H.apply e) (h ++ [e]) rest
  | H, h, .duties n :: rest =>
    (∀ i, Returned mod env store 19
      ([i] ++ (H.notice n).list ++ [bit n.authoritative, bit n.military, 6])
      ([i, 0] ++ (H.notice n).list ++ noticeDuties h n)) ∧
      Calls mod env store H h rest
  | H, h, .advisoryStatus a t :: rest =>
    (∃ st, (∀ st', AdvisoryHolds h a t st' ↔ st' = st) ∧
      ∀ i, Returned mod env store 22 ([i] ++ (H.advisory a).list ++ [a.deadline, 2, t])
        ([i, 0] ++ (H.advisory a).list ++ [advisoryCodeOf st])) ∧
      Calls mod env store H h rest
  | H, h, .pilotStatus p :: rest =>
    (∀ i, Returned mod env store 25
      ([i] ++ (H.pilot p).list ++ [(H.cond p.condition).disordered, 8])
      ([i, 0] ++ (H.pilot p).list ++ pilotDuties h p)) ∧
      Calls mod env store H h rest
  | H, h, .authorize a t :: rest =>
    (∃ (sts : List Status) (d : Decision),
      List.Forall₂ (fun ρ st => (∀ st', Holds h ρ t st' ↔ st' = st) ∧
        ∀ i, Returned mod env store 16
          ([i] ++ (H.cond ρ.condition).list ++ (H.row ρ).list ++ [t]) [i, 0, st.code])
        a.required sts ∧
      Folds mod env store 1 (sts.map Status.code) (decisionCode d) ∧
      ∀ d', Decides h a t d' ↔ d' = d) ∧
      Calls mod env store H h rest

theorem folds (env : HostEnv Unit) (store : Store Unit) (l : List UInt64) (acc : UInt64) :
    Folds compiled.module env store acc l (l.foldl (fun acc st => (decision 0 acc st).2) acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons st rest ih =>
    refine ⟨fun i => ?_, ih _⟩
    have call := call_decision env store i acc st
    have e : decision i acc st = (i, (decision 0 acc st).2) := by
      rw [decision_eq, decision_eq]
    rw [e] at call
    exact call

theorem forall₂_map {α β : Type} (l : List α) (f : α → β) (P : α → β → Prop)
    (h : ∀ x ∈ l, P x (f x)) : List.Forall₂ P l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons x rest ih =>
    exact .cons (h x (.head _)) (ih fun y mem => h y (.tail _ mem))

theorem bit_not_lt (a v : UInt64) : bit (!decide (a < v)) = ind (v ≤ a) := by
  by_cases up : a < v
  · simp [up, bit, ind, UInt64.not_le.mpr up]
  · simp [up, bit, ind, UInt64.not_lt.mp up]

theorem cond_means {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c : UInt64) :
    CondMeans h c (H.cond c) := cond_spec rep c

theorem pilot_list (i : UInt64) {w : PilotWords} (ok : pilotValid w = true) {d : UInt64}
    (okd : isFlag d = true) {tag : UInt64} (le : tag ≤ 8) :
    (pilot i w d tag).list = [i, 0] ++ (pilotStep w d tag).list ++
      pilotFlagWords (pilotStep w d tag) d := by
  rw [pilot_reply i ok okd le]
  rfl

theorem pilot_stored_eq {w : PilotWords} (ok : pilotValid w = true) {d : UInt64}
    (okd : isFlag d = true) {tag : UInt64} (le : tag ≤ 8) :
    (pilot 0 w d tag).words = pilotStep w d tag := by
  rw [pilot_reply 0 ok okd le]

theorem disordered_flag {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c : UInt64) :
    isFlag (H.cond c).disordered = true := by
  have ok := (rep.conds c).1
  simp only [condValid, Bool.and_eq_true] at ok
  exact ok.1.2

theorem event_calls (env : HostEnv Unit) (store : Store Unit) {H : Host}
    {h : List (Event UInt64)} (rep : H.Represents h) (e : Event UInt64) :
    EventCalls compiled.module env store H h e := by
  have rep' := rep.step e
  cases e with
  | change c v =>
    have okc := (rep.conds c).1
    obtain ⟨_, _, _, _, dist, _⟩ := condition_change 0 v okc
    have ver := (cond_spec rep c).1
    have cond' : (H.apply (.change c v)).cond c = (condition 0 0 (H.cond c) v).words := by
      rw [change_cond]
      simp
    refine ⟨fun i => ?_, cond_means rep' c, fun σ w stored same le i => ?_,
      fun q w stored same i => ?_⟩
    · have call := call_condition env store i 0 (H.cond c) v
      obtain ⟨hi, hc, _, _, hd, _⟩ := condition_change i v okc
      have hw := (condition_words i 0 (H.cond c) v).1
      have reply : (condition i 0 (H.cond c) v).list =
          [i, 0] ++ ((H.apply (.change c v)).cond c).list ++ [ind (v ≤ version h c)] := by
        simp only [CondReply.list, hi, hc, hw, hd, cond', bit_not_lt, ver]
      rw [reply] at call
      exact call
    · have row : H.row σ = w := by simp [Host.row, stored]
      have oks : rowValid w = true := row ▸ (rep.rows σ).1
      have call := call_disturb env store i w
      obtain ⟨hi, hc, _, _⟩ := disturb_step i oks
      have hw := disturb_words i w
      have after : (H.apply (.change c v)).row σ = (disturb 0 w).words := by
        rw [change_row rep c v σ, ite_eq_left ⟨same, by rw [dist, bit_not_lt, ver]; simp [ind, le]⟩,
          row]
      have reply : (disturb i w).list = [i, 0] ++ ((H.apply (.change c v)).row σ).list := by
        simp only [RowReply.list, hi, hc, hw, after]
      rw [reply] at call
      exact call
    · have pq : H.pilot q = w := by simp [Host.pilot, stored]
      have okw : pilotValid w = true := pq ▸ (rep.pilots q).1
      have okd := disordered_flag rep' c
      have call := call_pilot env store i w ((H.apply (.change c v)).cond c).disordered 7
      rw [pilot_list i okw okd (by decide)] at call
      have after : (H.apply (.change c v)).pilot q =
          pilotStep w ((H.apply (.change c v)).cond c).disordered 7 := by
        rw [change_pilot rep c v q, ite_eq_left same, pq, ← cond',
          pilot_stored_eq okw okd (by decide)]
      have duties := pilot_holds rep' q
      rw [after, same] at duties
      rw [after, ← duties]
      exact call
  | recover c v =>
    refine ⟨fun i => ?_, cond_means rep' c⟩
    have call := call_condition env store i 1 (H.cond c) v
    obtain ⟨hi, hc, _, ok0⟩ := condition_raw i 1 (H.cond c) v
    have okc := (rep.conds c).1
    have code : (condition i 1 (H.cond c) v).code = 0 := by simp [hc, okc]
    obtain ⟨_, _, t1⟩ := ok0 code
    obtain ⟨_, hd, _⟩ := t1 rfl
    have hw := (condition_words i 1 (H.cond c) v).1
    have cond' : (H.apply (.recover c v)).cond c = (condition 0 1 (H.cond c) v).words := by
      simp [Host.cond, Host.apply]
    have reply : (condition i 1 (H.cond c) v).list =
        [i, 0] ++ ((H.apply (.recover c v)).cond c).list ++ [0] := by
      simp only [CondReply.list, hi, code, hw, hd, cond']
    rw [reply] at call
    exact call
  | report ρ r =>
    intro i
    have call := call_report env store i (H.cond ρ.condition) (H.row ρ) (reportWords r)
    obtain ⟨hi, hc, _, _⟩ := report_step (x := reportWords r) i (rep.conds ρ.condition).1
      (rep.rows ρ).1 (outcomeWord_le r.outcome)
    have hw := report_words_id i (H.cond ρ.condition) (H.row ρ) (reportWords r)
    have reply : (report i (H.cond ρ.condition) (H.row ρ) (reportWords r)).list =
        [i, 0] ++ ((H.apply (.report ρ r)).row ρ).list := by
      simp only [RowReply.list, hi, hc, hw, report_row]
    rw [reply] at call
    exact call
  | query ρ t =>
    obtain ⟨eq, holds⟩ := status_holds rep ρ t
    refine ⟨(run h).status ρ t, holds, fun i => ?_⟩
    have call := call_status env store i (H.cond ρ.condition) (H.row ρ) t
    rw [status_reply i (rep.conds ρ.condition).1 (rep.rows ρ).1 t, eq] at call
    exact call
  | notice n s =>
    intro i
    have ok := (rep.notices n).1
    have call := call_notice env store i (H.notice n) (bit n.authoritative) (bit n.military)
      (noticeTag s)
    rw [notice_reply i ok _ _ (noticeTag_le s)] at call
    have after : (H.apply (.notice n s)).notice n = noticeStep (H.notice n) (noticeTag s) := by
      rw [notice_stored, notice_reply 0 ok _ _ (noticeTag_le s)]
    have duties := notice_flags rep' n
    rw [after] at duties
    rw [after, ← duties]
    exact call
  | advisory a s =>
    intro i
    have ok := (rep.advisories a).1
    have call := call_advisory env store i (H.advisory a) a.deadline (advisoryTag s).1
      (advisoryTag s).2
    have hw := advisory_words i (H.advisory a) a.deadline (advisoryTag s).1 (advisoryTag s).2
    rw [← advisory_stored] at hw
    cases s with
    | opened =>
      obtain ⟨r, _, _⟩ := advisory_open i ok a.deadline
      simp only [advisoryTag] at call hw ⊢
      rw [r] at call hw
      rw [← hw]
      exact call
    | issued x =>
      obtain ⟨hi, hc, hs, _, _⟩ := advisory_issue i ok a.deadline x
      simp only [advisoryTag] at call hw ⊢
      have reply : (advisory i (H.advisory a) a.deadline 1 x).list =
          [i, 0] ++ ((H.apply (.advisory a (.issued x))).advisory a).list ++ [0] := by
        simp only [AdvisoryReply.list, hi, hc, hs, hw]
      rw [reply] at call
      exact call
  | pilot p s =>
    intro i
    have ok := (rep.pilots p).1
    have okd := disordered_flag rep p.condition
    have call := call_pilot env store i (H.pilot p) (H.cond p.condition).disordered (pilotTag s)
    rw [pilot_list i ok okd (pilotTag_le' s)] at call
    have after : (H.apply (.pilot p s)).pilot p =
        pilotStep (H.pilot p) (H.cond p.condition).disordered (pilotTag s) := by
      rw [pilot_stored, pilot_stored_eq ok okd (pilotTag_le' s)]
    have duties := pilot_holds rep' p
    have same : (H.apply (.pilot p s)).cond p.condition = H.cond p.condition := rfl
    rw [after, same] at duties
    rw [after, ← duties]
    exact call

theorem calls_from (env : HostEnv Unit) (store : Store Unit) (H : Host) (h : List (Event UInt64))
    (cmds : List Command) (rep : H.Represents h) : Calls compiled.module env store H h cmds := by
  induction cmds generalizing H h with
  | nil => exact rep
  | cons x rest ih =>
    cases x with
    | event e => exact ⟨event_calls env store rep e, ih _ _ (rep.step e)⟩
    | duties n =>
      refine ⟨fun i => ?_, ih H h rep⟩
      have ok := (rep.notices n).1
      have call := call_notice env store i (H.notice n) (bit n.authoritative) (bit n.military) 6
      rw [notice_reply i ok _ _ (by decide), noticeStep_six] at call
      rw [← notice_flags rep n]
      exact call
    | advisoryStatus a t =>
      refine ⟨⟨_, fun st => advisory_holds rep a t st, fun i => ?_⟩, ih H h rep⟩
      have call := call_advisory env store i (H.advisory a) a.deadline 2 t
      rw [advisory_query i (rep.advisories a).1 a.deadline t] at call
      exact call
    | pilotStatus p =>
      refine ⟨fun i => ?_, ih H h rep⟩
      have ok := (rep.pilots p).1
      have okd := disordered_flag rep p.condition
      have call := call_pilot env store i (H.pilot p) (H.cond p.condition).disordered 8
      rw [pilot_list i ok okd (by decide), pilot_query, pilot_holds rep p] at call
      exact call
    | authorize a t =>
      refine ⟨⟨a.required.map fun ρ => (run h).status ρ t, (run h).decision a t, ?_, ?_,
        (decision_holds h a t).2⟩, ih H h rep⟩
      · refine forall₂_map _ _ _ fun ρ _ => ⟨(status_holds rep ρ t).2, fun i => ?_⟩
        have call := call_status env store i (H.cond ρ.condition) (H.row ρ) t
        rw [status_reply i (rep.conds ρ.condition).1 (rep.rows ρ).1 t,
          (status_holds rep ρ t).1] at call
        exact call
      · have f := folds env store ((a.required.map fun ρ => (run h).status ρ t).map Status.code) 1
        rw [List.foldl_map, (decision_holds h a t).1] at f
        exact f

/-- End to end: for every finite list of commands, the calls of a host that starts with no
stored words and stores `Host.apply` after each event meet `Calls`. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (cmds : List Command),
    Calls mod env store Host.empty [] cmds

theorem series : Series compiled.module :=
  fun env store cmds => calls_from env store Host.empty [] cmds represents_empty

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "condition", 5), (0, "report", 7),
    (0, "disturb", 8), (0, "status", 16), (0, "notice", 19), (0, "advisory", 22),
    (0, "pilot", 25), (0, "decision", 26), (3, "allocCount", 2), (3, "freeCount", 3),
    (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "condition" = some 5 ∧ mod.findExport "report" = some 7 ∧
    mod.findExport "disturb" = some 8 ∧ mod.findExport "status" = some 16 ∧
    mod.findExport "notice" = some 19 ∧ mod.findExport "advisory" = some 22 ∧
    mod.findExport "pilot" = some 25 ∧ mod.findExport "decision" = some 26 ∧
    mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[5]? =
      some ⟨List.replicate 7 .i64, List.replicate 7 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[7]? =
      some ⟨List.replicate 21 .i64, List.replicate 12 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[8]? =
      some ⟨List.replicate 11 .i64, List.replicate 12 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[16]? =
      some ⟨List.replicate 16 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 10 .i64, List.replicate 12 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 7 .i64, List.replicate 6 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[25]? =
      some ⟨List.replicate 7 .i64, List.replicate 11 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[26]? =
      some ⟨List.replicate 3 .i64, List.replicate 2 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, compiled.validity.shape.start, compiled.initial⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! A run: runway 4L closes for snow removal and reopens. -/

namespace Snow

/-- Operations on 4L, surveillance, and the dependency of the pilot requests for 4L. -/
def operations : UInt64 := 1
def surveillance : UInt64 := 3
def dependency : UInt64 := 4

def usable : Row UInt64 := ⟨10, operations⟩
def vehicles : Row UInt64 := ⟨11, operations⟩
def position : Row UInt64 := ⟨13, surveillance⟩
def closure : Notice UInt64 := ⟨20, true, false⟩
def first : Request UInt64 := ⟨40, dependency⟩
def takeoff : Authorization UInt64 := ⟨position, [usable, vehicles]⟩

/-- 4L is usable until 11:59.  It closes for snow removal with vehicles on it, operations report
the closure, and the tower receives and copies the report.  A pilot asks to use 4L, and the
exchange reaches the controller's judgment. -/
def closed : List (Event UInt64) :=
  [.report usable ⟨1, 0, .positive, 600, 1159, 600⟩,
   .report position ⟨1, 0, .positive, 1100, 1500, 1100⟩,
   .change operations 1, .change dependency 1, .recover operations 1,
   .report usable ⟨2, 1, .negative, 1200, 2000, 1200⟩,
   .report vehicles ⟨2, 1, .negative, 1200, 2000, 1200⟩,
   .notice closure .received, .notice closure .copied,
   .pilot first .requested, .pilot first .informed, .pilot first .persisted,
   .pilot first .denied, .pilot first .insisted, .pilot first .judged]

/-- 4L reopens: a change of operations and of the dependency, the observed recovery of the open
state, and a positive report for it. -/
def reopened : List (Event UInt64) :=
  closed ++ [.change operations 2, .change dependency 2, .recover operations 2,
    .report usable ⟨3, 2, .positive, 1400, 1800, 1400⟩]

def commands : List Command :=
  reopened.map .event ++
    [.event (.query usable 1410), .event (.query vehicles 1410), .duties closure,
     .pilotStatus first, .authorize takeoff 1410]

end Snow

open Snow in
/-- The run of `Snow.commands`.  Before the reopening the request's words are stage 6 and the
pilot may be advised at own risk.  The reopening change of the dependency calls `condition` on
the dependency's words, which returns `disturb` 0, and then `pilot` with tag 7 on the request's
stored words and the new disordered word 0, which restarts the exchange: the request stands,
inform is due, the permission is withdrawn, and the host stores the reply's words.  At 14:10
usability is met on the new report, the vehicles' report for the closed state leaves that row
pending, the relay of the closure report remains due, and the takeoff is withheld. -/
theorem snow_removal (env : HostEnv Unit) (store : Store Unit) :
    Calls compiled.module env store Host.empty [] commands ∧
    (Host.ofHistory closed).pilot first = ⟨6, 1, 0, 0⟩ ∧ MayAdvise closed first ∧
    (Host.ofHistory (closed ++ [.change operations 2])).cond dependency = ⟨1, 1, 0, 0⟩ ∧
    (Host.ofHistory (closed ++ [.change operations 2])).pilot first = ⟨6, 1, 0, 0⟩ ∧
    Returned compiled.module env store 5 [105, 0, 1, 1, 0, 0, 2] [105, 0, 2, 1, 0, 0, 0] ∧
    Returned compiled.module env store 25 [106, 6, 1, 0, 0, 0, 7]
      [106, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] ∧
    (Host.ofHistory (closed ++ [.change operations 2, .change dependency 2])).cond dependency =
      ⟨2, 1, 0, 0⟩ ∧
    (Host.ofHistory (closed ++ [.change operations 2, .change dependency 2])).pilot first =
      ⟨1, 1, 0, 0⟩ ∧
    (Host.ofHistory reopened).cond operations = ⟨2, 0, 0, 0⟩ ∧
    (Host.ofHistory reopened).row usable = ⟨3, 2, 1, 1400, 1800, 1400, 0, 0, 1, 0⟩ ∧
    (Host.ofHistory reopened).row vehicles = ⟨2, 1, 2, 1200, 2000, 1200, 0, 0, 1, 0⟩ ∧
    (Host.ofHistory reopened).notice closure = ⟨1, 1, 0, 0, 0, 0⟩ ∧
    (Host.ofHistory reopened).pilot first = ⟨1, 1, 0, 0⟩ ∧
    Returned compiled.module env store 16
      [101, 2, 0, 0, 0, 3, 2, 1, 1400, 1800, 1400, 0, 0, 1, 0, 1410] [101, 0, 1] ∧
    Holds reopened usable 1410 .met ∧
    Returned compiled.module env store 16
      [102, 2, 0, 0, 0, 2, 1, 2, 1200, 2000, 1200, 0, 0, 1, 0, 1410] [102, 0, 3] ∧
    Holds reopened vehicles 1410 .pending ∧
    Returned compiled.module env store 19 [103, 1, 1, 0, 0, 0, 0, 1, 0, 6]
      [103, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0] ∧
    RelayDue reopened closure ∧ ¬ CopyDue reopened closure ∧
    Returned compiled.module env store 25 [104, 1, 1, 0, 0, 0, 8]
      [104, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] ∧
    InformDue reopened first ∧ ¬ MayAdvise reopened first ∧
    Decides reopened takeoff 1410 .withheld := by
  have c105 := call_condition env store 105 0 ⟨1, 1, 0, 0⟩ 2
  have c106 := call_pilot env store 106 ⟨6, 1, 0, 0⟩ 0 7
  have c101 := call_status env store 101 ⟨2, 0, 0, 0⟩
    ⟨3, 2, 1, 1400, 1800, 1400, 0, 0, 1, 0⟩ 1410
  have c102 := call_status env store 102 ⟨2, 0, 0, 0⟩
    ⟨2, 1, 2, 1200, 2000, 1200, 0, 0, 1, 0⟩ 1410
  have c103 := call_notice env store 103 ⟨1, 1, 0, 0, 0, 0⟩ 1 0 6
  have c104 := call_pilot env store 104 ⟨1, 1, 0, 0⟩ 0 8
  rw [show (condition 105 0 ⟨1, 1, 0, 0⟩ 2).list = [105, 0, 2, 1, 0, 0, 0] by decide] at c105
  rw [show (pilot 106 ⟨6, 1, 0, 0⟩ 0 7).list = [106, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] by decide]
    at c106
  rw [show (status 101 ⟨2, 0, 0, 0⟩ ⟨3, 2, 1, 1400, 1800, 1400, 0, 0, 1, 0⟩ 1410).list =
    [101, 0, 1] by decide] at c101
  rw [show (status 102 ⟨2, 0, 0, 0⟩ ⟨2, 1, 2, 1200, 2000, 1200, 0, 0, 1, 0⟩ 1410).list =
    [102, 0, 3] by decide] at c102
  rw [show (notice 103 ⟨1, 1, 0, 0, 0, 0⟩ 1 0 6).list = [103, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0] by
    decide] at c103
  rw [show (pilot 104 ⟨1, 1, 0, 0⟩ 0 8).list = [104, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] by decide]
    at c104
  refine ⟨series env store commands, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, c105, c106, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, c101,
    by decide +kernel, c102, by decide +kernel, c103, by decide +kernel, by decide +kernel, c104,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms call_condition
#print axioms call_report
#print axioms call_disturb
#print axioms call_status
#print axioms call_notice
#print axioms call_advisory
#print axioms call_pilot
#print axioms call_decision
#print axioms behavior
#print axioms series
#print axioms interface
#print axioms snow_removal

end Demos.ATC.Conditions
