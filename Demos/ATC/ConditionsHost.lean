module

public import Demos.ATC.ConditionsWords

@[expose] public section

/-! The host of the conditions words.  The decoders `CondWords.state`, `RowWords.state`,
`NoticeWords.state`, `AdvisoryWords.state`, and `PilotWords.state` read stored words as the
checker's states, and the lemmas below state each word function on valid words as the checker's
step.  `Host.Represents H h` states that every stored word is valid and decodes to the checker's
run of the history `h`, and `Host.Represents.step` that the calls of one event keep it.

## Rules that the theorems use

`Host.apply` and `Demos.ATC.Conditions.Calls` encode these rules, and
`Demos.ATC.Conditions.Series` holds for every host that follows them.

* Keys: a condition is addressed by its key word, a row by its key word and its condition's key
  word, a notice by its key word and its source's authoritative and military flags, an advisory
  by its key word and deadline, and a pilot request by its key word and the key word of the
  dependency to which its whole exchange is bound.  A report and a status call take the words of
  the row's condition, and a pilot call takes the disordered word of the request's dependency.
* Calls: each event and query uses the export and tag that `Demos.ATC.Conditions.EventCalls`
  and `Demos.ATC.Conditions.Calls` name, and an authorization calls `status` on its position row
  and each listed row and folds `decision` over the status words from 1.
* Storage: the tables start empty.  After the call of an event with code 0 the host stores the
  reply's words under the call's key, a query stores nothing, and the host changes stored words
  in no other way.  A key without stored words
  has zero words, except that a row whose condition's `ever` word is 1 starts with `unsettled`
  1.  Stored words last until a later call returns new words for their key, among them the
  `disturb` and tag-7 calls of a change; a query returns the words unchanged.
* Lifetime of requests: the host never removes stored words.  Every stored request bound to a
  dependency receives the tag-7 call at every change of the dependency, also after the host has
  stopped reading its duties, so the calls of a change grow with the requests stored for its
  dependency.  A host that retires a request falls outside these theorems.
* Changes: after the call of a change, and before any other call, the host calls `disturb` on
  each stored row of the condition when the reply's last word is 1, and `pilot` with tag 7 on
  each stored request bound to the condition, and stores the replies.
* Order: the host makes the calls of the events in the order of the events, one call at a time.
  The calls of one event, and the `status` and `decision` calls of one authorization, run with
  no other call between them.

## Obligations that the theorems do not use

`Demos.ATC.Conditions.Series` holds for every history and every identity word.  Two further rules
make its answers the right ones for the airport and its replies attributable to their calls.

* Events: the events meet the caller obligations of the specification module, among them that
  every event of a key carries the same words, that a change of a request's dependency arrives
  with every material change before any read or later step of the request, and that a change of
  closure status is a change event.
* Identity: the host gives every call a new identity word, for example from a counter, and
  matches each reply by the identity word that it returns.

The host reads answers from the status word of `status`, the version, `pending`, and
`disordered` words of a condition, the dues of `notice`, the flags of `pilot`, the status of an
advisory query, and the accumulator of `decision`, which the theorems state as the
specification's.  A row's words, an advisory's words, and a request's words hold the checker's
state, which `Host.Represents` relates to the checker's run.  A condition's `ever` word records
whether some change of it did not raise its version, and it sets the `unsettled` word of a row
without stored words.  Report times are clock readings in one scale: a report counts from its
receipt time `received` and during its lifetime from `start` to `stop`, both inclusive. -/

namespace Demos.ATC.Conditions

@[simp] theorem flag_zero : flag 0 = false := rfl
@[simp] theorem flag_one : flag 1 = true := rfl
@[simp] theorem isFlag_zero : isFlag 0 = true := rfl
@[simp] theorem isFlag_one : isFlag 1 = true := rfl

theorem word_beq (a b : UInt64) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem flag_bit (b : Bool) : flag (bit b) = b := by
  cases b <;> rfl

theorem isFlag_bit (b : Bool) : isFlag (bit b) = true := by
  cases b <;> rfl

theorem flag_cases {w : UInt64} (h : isFlag w = true) : w = 0 ∨ w = 1 := by
  have n := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
  simp only [UInt64.reduceToNat] at n
  have : w.toNat = 0 ∨ w.toNat = 1 := by omega
  rcases this with e | e
  · exact .inl (UInt64.toNat_inj.mp e)
  · exact .inr (UInt64.toNat_inj.mp e)

theorem bit_flag {w : UInt64} (h : isFlag w = true) : bit (flag w) = w := by
  rcases flag_cases h with rfl | rfl <;> rfl

@[reducible] def CondWords.state (w : CondWords) : CondState := condState w

def outcomeWord : Outcome → UInt64
  | .indeterminate => 0
  | .positive => 1
  | .negative => 2

def ReportWords.report (x : ReportWords) : Report :=
  ⟨x.revision, x.version, outcomeOf x.outcome, x.start, x.stop, x.received⟩

def reportWords (r : Report) : ReportWords :=
  ⟨r.revision, r.version, outcomeWord r.outcome, r.start, r.stop, r.received⟩

@[reducible] def RowWords.state (s : RowWords) : RowState := rowState s

def NoticeWords.state (w : NoticeWords) : NoticeState :=
  ⟨flag w.received, flag w.copied, flag w.confirmed, flag w.relayed, flag w.unreachable,
    flag w.notam⟩

def AdvisoryWords.state (w : AdvisoryWords) : AdvisoryState :=
  ⟨flag w.opened, flag w.issued, w.earliest⟩

def PilotWords.state (w : PilotWords) : PilotState :=
  ⟨w.stage, flag w.requested, flag w.improper, flag w.ownRisk⟩

/-- The tag of a notice step, in the order of `NoticeStep`. -/
def noticeTag : NoticeStep → UInt64
  | .received => 0
  | .copied => 1
  | .confirmed => 2
  | .relayed => 3
  | .unreachable => 4
  | .notam => 5

/-- The tag of a pilot step, in the order of `PilotStep`. -/
def pilotTag : PilotStep → UInt64
  | .requested => 0
  | .informed => 1
  | .persisted => 2
  | .denied => 3
  | .insisted => 4
  | .judged => 5
  | .advised => 6

def statusOf (code : UInt64) : Option Status :=
  if code = 1 then some .met else if code = 2 then some .failed else if code = 3 then some .pending
  else if code = 4 then some .unknown else if code = 5 then some .inconsistent else none

def advisoryCodeOf : AdvisoryStatus → UInt64
  | .closed => 1
  | .due => 2
  | .overdue => 3
  | .timely => 4
  | .late => 5

def decisionCode : Decision → UInt64
  | .eligible => 1
  | .refused => 2
  | .withheld => 3

theorem outcome_word (o : Outcome) : outcomeOf (outcomeWord o) = o := by
  cases o <;> rfl

theorem outcomeWord_le (o : Outcome) : outcomeWord o ≤ 2 := by
  cases o <;> decide

theorem outcome_cases {w : UInt64} (h : w ≤ 2) : w = 0 ∨ w = 1 ∨ w = 2 := by
  have n := UInt64.le_iff_toNat_le.mp h
  simp only [UInt64.reduceToNat] at n
  have : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 := by omega
  rcases this with e | e | e
  · exact .inl (UInt64.toNat_inj.mp e)
  · exact .inr (.inl (UInt64.toNat_inj.mp e))
  · exact .inr (.inr (UInt64.toNat_inj.mp e))

theorem outcomeOf_inj {a b : UInt64} (ha : a ≤ 2) (hb : b ≤ 2) :
    outcomeOf a = outcomeOf b ↔ a = b := by
  rcases outcome_cases ha with rfl | rfl | rfl <;> rcases outcome_cases hb with rfl | rfl | rfl <;>
    decide

theorem report_words (r : Report) : (reportWords r).report = r := by
  obtain ⟨a, b, o, c, d, e⟩ := r
  simp [reportWords, ReportWords.report, outcome_word]

/-! Words in host order. -/

def CondWords.list (w : CondWords) : List UInt64 := [w.version, w.pending, w.disordered, w.ever]

def ReportWords.list (x : ReportWords) : List UInt64 :=
  [x.revision, x.version, x.outcome, x.start, x.stop, x.received]

def RowWords.list (s : RowWords) : List UInt64 :=
  [s.revision, s.version, s.outcome, s.start, s.stop, s.received, s.conflict, s.forward,
    s.current, s.unsettled]

def NoticeWords.list (w : NoticeWords) : List UInt64 :=
  [w.received, w.copied, w.confirmed, w.relayed, w.unreachable, w.notam]

def AdvisoryWords.list (w : AdvisoryWords) : List UInt64 := [w.opened, w.issued, w.earliest]

def PilotWords.list (w : PilotWords) : List UInt64 := [w.stage, w.requested, w.improper, w.ownRisk]

def CondReply.list (r : CondReply) : List UInt64 := [r.id, r.code] ++ r.words.list ++ [r.disturb]

def RowReply.list (r : RowReply) : List UInt64 := [r.id, r.code] ++ r.words.list

def StatusReply.list (r : StatusReply) : List UInt64 := [r.id, r.code, r.status]

def NoticeReply.list (r : NoticeReply) : List UInt64 :=
  [r.id, r.code] ++ r.words.list ++ [r.copy, r.confirm, r.relay, r.notam]

def AdvisoryReply.list (r : AdvisoryReply) : List UInt64 :=
  [r.id, r.code] ++ r.words.list ++ [r.status]

def PilotReply.list (r : PilotReply) : List UInt64 :=
  [r.id, r.code] ++ r.words.list ++ [r.inform, r.deny, r.may, r.improper, r.ownRisk]

/-! Conditions. -/

theorem condValid_cases {w : CondWords} (ok : condValid w = true) :
    (w.pending = 0 ∨ w.pending = 1) ∧ (w.disordered = 0 ∨ w.disordered = 1) ∧
      (w.ever = 0 ∨ w.ever = 1) := by
  simp only [condValid, Bool.and_eq_true] at ok
  exact ⟨flag_cases ok.1.1, flag_cases ok.1.2, flag_cases ok.2⟩

theorem condition_change (id : UInt64) {w : CondWords} (v : UInt64) (ok : condValid w = true) :
    (condition id 0 w v).id = id ∧ (condition id 0 w v).code = 0 ∧
      (condition id 0 w v).words.state = w.state.change v ∧
      condValid (condition id 0 w v).words = true ∧
      (condition id 0 w v).disturb = bit !(decide (w.version < v)) ∧
      (condition id 0 w v).words.ever = bit (flag w.ever || !(decide (w.version < v))) := by
  obtain ⟨ver, pending, disordered, ever⟩ := w
  obtain ⟨p, d, e⟩ := condValid_cases ok
  simp only at p d e
  by_cases up : ver < v <;>
    rcases p with rfl | rfl <;> rcases d with rfl | rfl <;> rcases e with rfl | rfl <;>
    simp [condition, condValid, isFlag, CondWords.state, condState, CondState.change, flag, bit, up]

theorem condition_recover (id : UInt64) {w : CondWords} (v : UInt64) (ok : condValid w = true) :
    (condition id 1 w v).id = id ∧ (condition id 1 w v).code = 0 ∧
      (condition id 1 w v).words.state = w.state.recover v ∧
      condValid (condition id 1 w v).words = true ∧
      (condition id 1 w v).words.ever = w.ever := by
  obtain ⟨ver, pending, disordered, ever⟩ := w
  obtain ⟨p, d, e⟩ := condValid_cases ok
  simp only at p d e
  by_cases now : v = ver <;>
    rcases p with rfl | rfl <;> rcases d with rfl | rfl <;> rcases e with rfl | rfl <;>
    simp [condition, condValid, isFlag, CondWords.state, condState, CondState.recover, flag, now]

theorem zero_flag {w : UInt64} (h : isFlag w = true) : (w == 0) = !flag w := by
  rcases flag_cases h with rfl | rfl <;> rfl

/-! Rows. -/

theorem rowValid_iff {s : RowWords} :
    rowValid s = true ↔ s.outcome ≤ 2 ∧ isFlag s.conflict = true ∧ isFlag s.forward = true ∧
      isFlag s.current = true ∧ isFlag s.unsettled = true := by
  simp [rowValid, and_assoc]

theorem report_step (id : UInt64) {c : CondWords} {s : RowWords} {x : ReportWords}
    (okc : condValid c = true) (oks : rowValid s = true) (okx : x.outcome ≤ 2) :
    (report id c s x).id = id ∧ (report id c s x).code = 0 ∧
      (report id c s x).words.state = s.state.step c.state x.report ∧
      rowValid (report id c s x).words = true := by
  have valid : (condValid c && rowValid s && decide (x.outcome ≤ 2)) = true := by
    simp [okc, oks, okx]
  obtain ⟨so, sc, sf, scu, su⟩ := rowValid_iff.mp oks
  have cp : isFlag c.pending = true := by
    simp only [condValid, Bool.and_eq_true] at okc
    exact okc.1.1
  have cd : isFlag c.disordered = true := by
    simp only [condValid, Bool.and_eq_true] at okc
    exact okc.1.2
  unfold report RowState.step
  rw [ite_eq_left valid]
  by_cases fresh : s.revision < x.revision
  · rw [ite_eq_left fresh,
      ite_eq_left (show s.state.report.revision < x.report.revision from fresh)]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [RowWords.state, rowState, ReportWords.report, CondWords.state, condState, flag_bit,
        zero_flag cp,
        zero_flag cd, word_beq, flag_zero]
      simp only [flag, word_beq, RowState.mk.injEq, true_and]
      exact ⟨rfl, rfl, rfl⟩
    · simp [rowValid, isFlag_bit, okx]
  · rw [ite_eq_right fresh,
      ite_eq_right (show ¬ s.state.report.revision < x.report.revision from fresh)]
    have content : (x.version ≠ s.version ∨ x.outcome ≠ s.outcome ∨ x.start ≠ s.start ∨
        x.stop ≠ s.stop) ↔ x.report.content ≠ s.state.report.content := by
      simp only [ReportWords.report, RowWords.state, rowState, Report.content, ne_eq, Prod.mk.injEq,
        outcomeOf_inj okx so]
      constructor
      · rintro (h | h | h | h) ⟨a, b, c, d⟩ <;> contradiction
      · intro h
        by_cases a : x.version = s.version
        · by_cases b : x.outcome = s.outcome
          · by_cases c : x.start = s.start
            · exact .inr (.inr (.inr fun d => h ⟨a, b, c, d⟩))
            · exact .inr (.inr (.inl c))
          · exact .inr (.inl b)
        · exact .inl a
    by_cases clash : x.revision = s.revision ∧ s.revision ≠ 0 ∧
        (x.version ≠ s.version ∨ x.outcome ≠ s.outcome ∨ x.start ≠ s.start ∨ x.stop ≠ s.stop)
    · rw [ite_eq_left clash, ite_eq_left (show x.report.revision = s.state.report.revision ∧
          s.state.report.revision ≠ 0 ∧ x.report.content ≠ s.state.report.content from
          ⟨clash.1, clash.2.1, content.mp clash.2.2⟩)]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simp [RowWords.state, rowState]
      · simp [rowValid, so, sf, scu, su]
    · rw [ite_eq_right clash, ite_eq_right (show ¬ (x.report.revision = s.state.report.revision ∧
          s.state.report.revision ≠ 0 ∧ x.report.content ≠ s.state.report.content) from
          fun ⟨a, b, d⟩ => clash ⟨a, b, content.mpr d⟩)]
      exact ⟨rfl, rfl, rfl, oks⟩

theorem disturb_step (id : UInt64) {s : RowWords} (oks : rowValid s = true) :
    (disturb id s).id = id ∧ (disturb id s).code = 0 ∧
      (disturb id s).words.state = s.state.disturb ∧ rowValid (disturb id s).words = true := by
  obtain ⟨so, sc, sf, scu, su⟩ := rowValid_iff.mp oks
  unfold disturb
  rw [ite_eq_left oks]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [RowWords.state, rowState, RowState.disturb]
  · simp [rowValid, so, sc, sf, scu]

theorem status_code (c : CondWords) (s : RowWords) (t : UInt64) :
    statusCode c s t = (s.state.status c.state t).code := rfl

theorem status_reply (id : UInt64) {c : CondWords} {s : RowWords} (okc : condValid c = true)
    (oks : rowValid s = true) (t : UInt64) :
    status id c s t = ⟨id, 0, (s.state.status c.state t).code⟩ := by
  unfold status
  rw [ite_eq_left (by simp [okc, oks]), status_code c s t]

/-! Notices. -/

def noticeStepOf (tag : UInt64) : NoticeStep :=
  if tag = 0 then .received else if tag = 1 then .copied else if tag = 2 then .confirmed
  else if tag = 3 then .relayed else if tag = 4 then .unreachable else .notam

theorem noticeStepOf_tag (e : NoticeStep) : noticeStepOf (noticeTag e) = e := by
  cases e <;> rfl

theorem notice_step (w : NoticeWords) (ok : noticeValid w = true) (e : NoticeStep) :
    (noticeStep w (noticeTag e)).state = w.state.step e ∧
      noticeValid (noticeStep w (noticeTag e)) = true := by
  obtain ⟨r, c, f, l, u, n⟩ := w
  simp only [noticeValid, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a, b⟩, c'⟩, d⟩, f'⟩, g⟩ := ok
  rcases flag_cases a with rfl | rfl <;> rcases flag_cases b with rfl | rfl <;>
    rcases flag_cases c' with rfl | rfl <;> rcases flag_cases d with rfl | rfl <;>
    rcases flag_cases f' with rfl | rfl <;> rcases flag_cases g with rfl | rfl <;>
    cases e <;> decide

theorem notice_dues {κ : Type} (n : Notice κ) (w : NoticeWords) (ok : noticeValid w = true) :
    bit (w.received == 1 && w.copied == 0) = bit (w.state.dues n).copy ∧
      bit (w.received == 1 && bit n.authoritative == 0 && bit n.military == 0 && w.confirmed == 0) =
        bit (w.state.dues n).confirm ∧
      bit (w.received == 1 && w.relayed == 0) = bit (w.state.dues n).relay ∧
      bit (w.unreachable == 1 && w.notam == 0) = bit (w.state.dues n).notam := by
  obtain ⟨r, c, f, l, u, m⟩ := w
  obtain ⟨k, au, mi⟩ := n
  simp only [noticeValid, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a, b⟩, c'⟩, d⟩, f'⟩, g⟩ := ok
  rcases flag_cases a with rfl | rfl <;> rcases flag_cases b with rfl | rfl <;>
    rcases flag_cases c' with rfl | rfl <;> rcases flag_cases d with rfl | rfl <;>
    rcases flag_cases f' with rfl | rfl <;> rcases flag_cases g with rfl | rfl <;>
    cases au <;> cases mi <;> simp only [NoticeState.dues] <;> decide

/-! Advisories. -/

theorem advisory_code {w : AdvisoryWords} (ok : advisoryValid w = true) (deadline t : UInt64) :
    advisoryCode w deadline t = advisoryCodeOf (w.state.status deadline t) := by
  obtain ⟨o, i, e⟩ := w
  simp only [advisoryValid, Bool.and_eq_true] at ok
  rcases flag_cases ok.1 with rfl | rfl <;> rcases flag_cases ok.2 with rfl | rfl <;>
    by_cases a : e ≤ t <;> by_cases b : e ≤ deadline <;> by_cases c : t ≤ deadline <;>
    simp [advisoryCode, AdvisoryState.status, AdvisoryWords.state, advisoryCodeOf, a, b, c]

theorem advisory_open (id : UInt64) {w : AdvisoryWords} (ok : advisoryValid w = true)
    (deadline : UInt64) :
    advisory id w deadline 0 0 = ⟨id, 0, ⟨1, w.issued, w.earliest⟩, 0⟩ ∧
      (AdvisoryWords.mk 1 w.issued w.earliest).state = w.state.step .opened ∧
      advisoryValid ⟨1, w.issued, w.earliest⟩ = true := by
  simp only [advisoryValid, Bool.and_eq_true] at ok
  refine ⟨by simp [advisory, advisoryValid, ok.1, ok.2], ?_, by simp [advisoryValid, ok.2]⟩
  simp [AdvisoryWords.state, AdvisoryState.step, flag]

theorem advisory_issue (id : UInt64) {w : AdvisoryWords} (ok : advisoryValid w = true)
    (deadline x : UInt64) :
    (advisory id w deadline 1 x).id = id ∧ (advisory id w deadline 1 x).code = 0 ∧
      (advisory id w deadline 1 x).status = 0 ∧
      (advisory id w deadline 1 x).words.state = w.state.step (.issued x) ∧
      advisoryValid (advisory id w deadline 1 x).words = true := by
  have ok' := ok
  simp only [advisoryValid, Bool.and_eq_true] at ok'
  obtain ⟨o, i⟩ := ok'
  rcases flag_cases o with ho | ho <;> rcases flag_cases i with hi | hi <;>
    by_cases le : w.earliest ≤ x <;>
    simp [advisory, advisoryValid, AdvisoryWords.state, AdvisoryState.step, flag, ho, hi, le,
      isFlag]

theorem advisory_query (id : UInt64) {w : AdvisoryWords} (ok : advisoryValid w = true)
    (deadline t : UInt64) :
    advisory id w deadline 2 t = ⟨id, 0, w, advisoryCodeOf (w.state.status deadline t)⟩ := by
  simp [advisory, ok, advisory_code ok]

/-! Pilot requests. -/

def pilotStepOf (tag : UInt64) : PilotStep :=
  if tag = 0 then .requested else if tag = 1 then .informed else if tag = 2 then .persisted
  else if tag = 3 then .denied else if tag = 4 then .insisted else if tag = 5 then .judged
  else .advised

theorem pilotTag_le (e : PilotStep) : pilotTag e ≤ 6 := by
  cases e <;> decide

theorem chainAt_tag (e : PilotStep) (k : UInt64) (lt : k < 7) :
    e = chainAt k ↔ pilotTag e = k := by
  have small : k.toNat < 7 := UInt64.lt_iff_toNat_lt.mp lt
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
    have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨
        k.toNat = 6 := by omega
    rcases this with e | e | e | e | e | e | e <;> simp [← UInt64.toNat_inj, e]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases e <;> decide

theorem pilotValid_iff {w : PilotWords} :
    pilotValid w = true ↔ w.stage ≤ 7 ∧ isFlag w.requested = true ∧ isFlag w.improper = true ∧
      isFlag w.ownRisk = true := by
  simp [pilotValid, and_assoc]

theorem pilot_step {w : PilotWords} (ok : pilotValid w = true) {d : UInt64} (okd : isFlag d = true)
    (c : CondState) (cd : c.disordered = flag d) (e : PilotStep) :
    (pilotStep w d (pilotTag e)).state = w.state.step c e ∧
      pilotValid (pilotStep w d (pilotTag e)) = true := by
  obtain ⟨st, rq, im, ow⟩ := pilotValid_iff.mp ok
  have le := pilotTag_le e
  have no7 : pilotTag e ≠ 7 := by cases e <;> decide
  have no8 : pilotTag e ≠ 8 := by cases e <;> decide
  unfold pilotStep
  rw [ite_eq_right no7, ite_eq_right no8]
  refine ⟨?_, ?_⟩
  · have stage : (if w.stage < 7 ∧ pilotTag e = w.stage then w.stage + 1 else w.stage) =
        (if w.stage < 7 ∧ e = chainAt w.stage then w.stage + 1 else w.stage) := by
      by_cases lt : w.stage < 7
      · simp only [lt, true_and, chainAt_tag e w.stage lt]
      · simp [lt]
    simp only [PilotWords.state, PilotState.step, PilotState.mayAdvise, stage, flag_bit, cd,
      zero_flag okd]
    congr 1 <;> cases e <;> simp [pilotTag, flag] <;> rfl
  · refine pilotValid_iff.mpr ⟨?_, isFlag_bit _, isFlag_bit _, isFlag_bit _⟩
    split
    · next h =>
      have := UInt64.lt_iff_toNat_lt.mp h.1
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
      simp only [UInt64.reduceToNat] at this ⊢
      omega
    · exact st

theorem pilot_restart {w : PilotWords} (ok : pilotValid w = true) (d : UInt64) :
    (pilotStep w d 7).state = w.state.restart ∧ pilotValid (pilotStep w d 7) = true := by
  obtain ⟨st, rq, im, ow⟩ := pilotValid_iff.mp ok
  rcases flag_cases rq with h | h <;>
    simp [pilotStep, PilotWords.state, PilotState.restart, flag, h, pilotValid, im, ow]

theorem pilot_query (w : PilotWords) (d : UInt64) : pilotStep w d 8 = w := by
  simp [pilotStep]

theorem pilot_flags {w : PilotWords} (ok : pilotValid w = true) {d : UInt64}
    (okd : isFlag d = true) (c : CondState) (cd : c.disordered = flag d) :
    bit (w.stage == 1) = bit w.state.informDue ∧ bit (w.stage == 3) = bit w.state.denyDue ∧
      bit (d == 0 && decide (6 ≤ w.stage)) = bit (w.state.mayAdvise c) ∧
      w.improper = bit w.state.improper ∧ w.ownRisk = bit w.state.ownRisk := by
  obtain ⟨st, rq, im, ow⟩ := pilotValid_iff.mp ok
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : w.stage = 1 <;> simp [PilotWords.state, PilotState.informDue, h, word_beq]
  · by_cases h : w.stage = 3 <;> simp [PilotWords.state, PilotState.denyDue, h, word_beq]
  · rcases flag_cases okd with rfl | rfl <;> by_cases h : 6 ≤ w.stage <;>
      simp [PilotWords.state, PilotState.mayAdvise, cd, h]
  · exact (bit_flag im).symm
  · exact (bit_flag ow).symm

/-! Decisions. -/

theorem decision_fold (id : UInt64) (sts : List Status) :
    (sts.foldl (fun acc st => (decision id acc st.code).2) 1) =
      if sts.any (· == .failed) then 2 else if sts.all (· == .met) then 1 else 3 := by
  have step : ∀ (acc : UInt64) (st : Status), acc = 1 ∨ acc = 2 ∨ acc = 3 →
      (decision id acc st.code).2 =
        if acc = 2 ∨ st = .failed then 2 else if acc = 3 ∨ st ≠ .met then 3 else 1 := by
    intro acc st h
    rcases h with rfl | rfl | rfl <;> cases st <;> rfl
  suffices ∀ acc, acc = 1 ∨ acc = 2 ∨ acc = 3 →
      sts.foldl (fun acc st => (decision id acc st.code).2) acc =
        if acc = 2 ∨ sts.any (· == .failed) then 2
        else if acc = 3 ∨ !sts.all (· == .met) then 3 else 1 by
    rw [this 1 (.inl rfl)]
    cases a : sts.any (· == .failed) <;> cases b : sts.all (· == .met) <;> simp
  induction sts with
  | nil =>
    intro acc h
    rcases h with rfl | rfl | rfl <;> rfl
  | cons st rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    have next : (decision id acc st.code).2 = 1 ∨ (decision id acc st.code).2 = 2 ∨
        (decision id acc st.code).2 = 3 := by
      rcases h with rfl | rfl | rfl <;> cases st <;> simp [decision, Status.code]
    rw [ih _ next, step acc st h]
    rcases h with rfl | rfl | rfl <;> cases st <;> simp

/-! Replies on valid words. -/

theorem notice_reply (id : UInt64) {w : NoticeWords} (ok : noticeValid w = true) (au mi : Bool)
    {tag : UInt64} (le : tag ≤ 6) :
    notice id w (bit au) (bit mi) tag =
      ⟨id, 0, noticeStep w tag,
        bit ((noticeStep w tag).received == 1 && (noticeStep w tag).copied == 0),
        bit ((noticeStep w tag).received == 1 && bit au == 0 && bit mi == 0 &&
          (noticeStep w tag).confirmed == 0),
        bit ((noticeStep w tag).received == 1 && (noticeStep w tag).relayed == 0),
        bit ((noticeStep w tag).unreachable == 1 && (noticeStep w tag).notam == 0)⟩ := by
  simp [notice, ok, isFlag_bit, le]

theorem noticeStep_six (w : NoticeWords) : noticeStep w 6 = w := by
  simp [noticeStep]

theorem noticeTag_le (s : NoticeStep) : noticeTag s ≤ 6 := by
  cases s <;> decide

theorem notice_valid {w : NoticeWords} (ok : noticeValid w = true) (s : NoticeStep) :
    noticeValid (noticeStep w (noticeTag s)) = true := (notice_step w ok s).2

theorem pilot_reply (id : UInt64) {w : PilotWords} (ok : pilotValid w = true) {d : UInt64}
    (okd : isFlag d = true) {tag : UInt64} (le : tag ≤ 8) :
    pilot id w d tag =
      ⟨id, 0, pilotStep w d tag, bit ((pilotStep w d tag).stage == 1),
        bit ((pilotStep w d tag).stage == 3),
        bit (d == 0 && decide (6 ≤ (pilotStep w d tag).stage)),
        (pilotStep w d tag).improper, (pilotStep w d tag).ownRisk⟩ := by
  simp [pilot, ok, okd, le]

theorem pilotTag_le' (s : PilotStep) : pilotTag s ≤ 8 := by
  cases s <;> decide

/-! Raw words. -/

/-- An indicator word. -/
def ind (p : Prop) [Decidable p] : UInt64 := if p then 1 else 0

theorem bit_ind {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) : bit b = ind p := by
  cases b <;> by_cases q : p <;> simp_all [bit, ind]

theorem one_lt_iff (tag : UInt64) : 1 < tag ↔ tag ≠ 0 ∧ tag ≠ 1 := by
  rw [UInt64.lt_iff_toNat_lt, ne_eq, ne_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj]
  simp only [UInt64.reduceToNat]
  omega

theorem two_lt_iff (tag : UInt64) : 2 < tag ↔ tag ≠ 0 ∧ tag ≠ 1 ∧ tag ≠ 2 := by
  rw [UInt64.lt_iff_toNat_lt, ne_eq, ne_eq, ne_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj,
    ← UInt64.toNat_inj]
  simp only [UInt64.reduceToNat]
  omega

theorem noticeTag_of {tag : UInt64} (le : tag ≤ 5) : noticeTag (noticeStepOf tag) = tag := by
  have small : tag.toNat ≤ 5 := UInt64.le_iff_toNat_le.mp le
  have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 := by
    have : tag.toNat = 0 ∨ tag.toNat = 1 ∨ tag.toNat = 2 ∨ tag.toNat = 3 ∨ tag.toNat = 4 ∨
        tag.toNat = 5 := by omega
    rcases this with e | e | e | e | e | e <;> simp [← UInt64.toNat_inj, e]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pilotTag_of {tag : UInt64} (le : tag ≤ 6) : pilotTag (pilotStepOf tag) = tag := by
  have small : tag.toNat ≤ 6 := UInt64.le_iff_toNat_le.mp le
  have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 := by
    have : tag.toNat = 0 ∨ tag.toNat = 1 ∨ tag.toNat = 2 ∨ tag.toNat = 3 ∨ tag.toNat = 4 ∨
        tag.toNat = 5 ∨ tag.toNat = 6 := by omega
    rcases this with e | e | e | e | e | e | e <;> simp [← UInt64.toNat_inj, e]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `condition` on any words: code 2 for invalid words, 1 for a tag above 1, and 0 otherwise,
with the stored words unchanged for a nonzero code. -/
theorem condition_raw (id tag : UInt64) (w : CondWords) (v : UInt64) :
    (condition id tag w v).id = id ∧
      (condition id tag w v).code = (if condValid w = false then 2 else if 1 < tag then 1 else 0) ∧
      ((condition id tag w v).code ≠ 0 →
        (condition id tag w v).words = w ∧ (condition id tag w v).disturb = 0) ∧
      ((condition id tag w v).code = 0 → condValid (condition id tag w v).words = true ∧
        (tag = 0 → (condition id tag w v).words.state = w.state.change v ∧
          (condition id tag w v).disturb = ind (v ≤ w.version) ∧
          (condition id tag w v).words.ever = (if v ≤ w.version then 1 else w.ever)) ∧
        (tag = 1 → (condition id tag w v).words.state = w.state.recover v ∧
          (condition id tag w v).disturb = 0 ∧ (condition id tag w v).words.ever = w.ever)) := by
  cases ok : condValid w
  · simp [condition, ok]
  · by_cases t0 : tag = 0
    · subst t0
      obtain ⟨i, c, st, ok', d, e⟩ := condition_change id v ok
      refine ⟨i, by simp [c], fun n => absurd c n, fun _ => ⟨ok', fun _ => ⟨st, ?_, ?_⟩,
        fun h => absurd h (by decide)⟩⟩
      · rw [d]
        exact bit_ind (by simp [UInt64.not_lt])
      · rw [e]
        have fl : isFlag w.ever = true := by
          simp only [condValid, Bool.and_eq_true] at ok
          exact ok.2
        by_cases up : w.version < v
        · simp [up, UInt64.not_le.mpr up, bit_flag fl]
        · simp [up, UInt64.not_lt.mp up, bit]
    · by_cases t1 : tag = 1
      · subst t1
        obtain ⟨i, c, st, ok', e⟩ := condition_recover id v ok
        refine ⟨i, by simp [c], fun n => absurd c n,
          fun _ => ⟨ok', fun h => absurd h (by decide),
            fun _ => ⟨st, by by_cases now : v = w.version <;> simp [condition, ok, now], e⟩⟩⟩
      · have big : 1 < tag := (one_lt_iff tag).mpr ⟨t0, t1⟩
        simp [condition, ok, t0, t1, big]

theorem report_raw (id : UInt64) (c : CondWords) (s : RowWords) (x : ReportWords) :
    (report id c s x).id = id ∧
      (report id c s x).code =
        (if condValid c = true ∧ rowValid s = true ∧ x.outcome ≤ 2 then 0 else 2) ∧
      ((report id c s x).code ≠ 0 → (report id c s x).words = s) ∧
      ((report id c s x).code = 0 → rowValid (report id c s x).words = true ∧
        (report id c s x).words.state = s.state.step c.state x.report) := by
  by_cases ok : condValid c = true ∧ rowValid s = true ∧ x.outcome ≤ 2
  · obtain ⟨i, code, st, ok'⟩ := report_step id ok.1 ok.2.1 ok.2.2
    exact ⟨i, by simp [code, ok], fun n => absurd code n, fun _ => ⟨ok', st⟩⟩
  · have bad : (condValid c && rowValid s && decide (x.outcome ≤ 2)) = false := by
      simpa [and_assoc] using ok
    simp [report, bad, ok]

theorem disturb_raw (id : UInt64) (s : RowWords) :
    (disturb id s).id = id ∧ (disturb id s).code = (if rowValid s = true then 0 else 2) ∧
      ((disturb id s).code ≠ 0 → (disturb id s).words = s) ∧
      ((disturb id s).code = 0 → rowValid (disturb id s).words = true ∧
        (disturb id s).words.state = s.state.disturb) := by
  cases ok : rowValid s
  · simp [disturb, ok]
  · obtain ⟨i, code, st, ok'⟩ := disturb_step id ok
    exact ⟨i, by simp [code], fun n => absurd code n, fun _ => ⟨ok', st⟩⟩

theorem status_raw (id : UInt64) (c : CondWords) (s : RowWords) (t : UInt64) :
    status id c s t =
      if condValid c = true ∧ rowValid s = true then ⟨id, 0, (s.state.status c.state t).code⟩
      else ⟨id, 2, 0⟩ := by
  by_cases ok : condValid c = true ∧ rowValid s = true
  · rw [ite_eq_left ok, status_reply id ok.1 ok.2 t]
  · rw [ite_eq_right ok]
    have bad : (condValid c && rowValid s) = false := by simpa using ok
    simp [status, bad]

/-- The words of the outstanding copy, confirmation, relay, and NOTAM. -/
def duesWords (d : Dues) : List UInt64 := [bit d.copy, bit d.confirm, bit d.relay, bit d.notam]

theorem notice_raw (id : UInt64) (w : NoticeWords) (au mi tag : UInt64) :
    (notice id w au mi tag).id = id ∧
      (notice id w au mi tag).code =
        (if noticeValid w = true ∧ isFlag au = true ∧ isFlag mi = true then
          (if 6 < tag then 1 else 0) else 2) ∧
      ((notice id w au mi tag).code ≠ 0 → (notice id w au mi tag).words = w ∧
        (notice id w au mi tag).copy = 0 ∧ (notice id w au mi tag).confirm = 0 ∧
        (notice id w au mi tag).relay = 0 ∧ (notice id w au mi tag).notam = 0) ∧
      ((notice id w au mi tag).code = 0 → noticeValid (notice id w au mi tag).words = true ∧
        (tag ≤ 5 → (notice id w au mi tag).words.state = w.state.step (noticeStepOf tag)) ∧
        (tag = 6 → (notice id w au mi tag).words = w) ∧
        [(notice id w au mi tag).copy, (notice id w au mi tag).confirm,
          (notice id w au mi tag).relay, (notice id w au mi tag).notam] =
          duesWords ((notice id w au mi tag).words.state.dues
            (⟨0, flag au, flag mi⟩ : Notice UInt64))) := by
  by_cases ok : noticeValid w = true ∧ isFlag au = true ∧ isFlag mi = true
  · obtain ⟨okw, oka, okm⟩ := ok
    rw [ite_eq_left ⟨okw, oka, okm⟩]
    by_cases le : tag ≤ 6
    · have r := notice_reply id okw (flag au) (flag mi) le
      rw [bit_flag oka, bit_flag okm] at r
      rw [r, ite_eq_right (UInt64.not_lt.mpr le)]
      have valid : noticeValid (noticeStep w tag) = true := by
        by_cases five : tag ≤ 5
        · rw [← noticeTag_of five]
          exact notice_valid okw _
        · have : tag = 6 := by
            have a := UInt64.le_iff_toNat_le.mp le
            have b : ¬ tag.toNat ≤ 5 := fun x => five (UInt64.le_iff_toNat_le.mpr x)
            simp only [UInt64.reduceToNat] at a b
            exact UInt64.toNat_inj.mp (by simp only [UInt64.reduceToNat]; omega)
          rw [this, noticeStep_six]
          exact okw
      refine ⟨rfl, rfl, fun n => absurd rfl n, fun _ => ⟨valid, fun five => ?_, fun six => ?_, ?_⟩⟩
      · have st := (notice_step w okw (noticeStepOf tag)).1
        rw [noticeTag_of five] at st
        exact st
      · rw [six, noticeStep_six]
      · obtain ⟨a, b, c, d⟩ := notice_dues (⟨0, flag au, flag mi⟩ : Notice UInt64) _ valid
        simp only [bit_flag oka, bit_flag okm] at b
        simp only [duesWords, a, b, c, d]
    · have big : 6 < tag := UInt64.not_le.mp le
      simp [notice, okw, oka, okm, le, big]
  · rw [ite_eq_right ok]
    have bad : (noticeValid w && isFlag au && isFlag mi) = false := by
      simpa [and_assoc] using ok
    simp [notice, bad]

theorem advisory_raw (id : UInt64) (w : AdvisoryWords) (deadline tag x : UInt64) :
    (advisory id w deadline tag x).id = id ∧
      (advisory id w deadline tag x).code =
        (if advisoryValid w = true then (if 2 < tag then 1 else 0) else 2) ∧
      ((advisory id w deadline tag x).code ≠ 0 →
        (advisory id w deadline tag x).words = w ∧ (advisory id w deadline tag x).status = 0) ∧
      ((advisory id w deadline tag x).code = 0 →
        advisoryValid (advisory id w deadline tag x).words = true ∧
        (tag = 0 → (advisory id w deadline tag x).words.state = w.state.step .opened ∧
          (advisory id w deadline tag x).status = 0) ∧
        (tag = 1 → (advisory id w deadline tag x).words.state = w.state.step (.issued x) ∧
          (advisory id w deadline tag x).status = 0) ∧
        (tag = 2 → (advisory id w deadline tag x).words = w ∧
          (advisory id w deadline tag x).status = advisoryCodeOf (w.state.status deadline x))) := by
  cases ok : advisoryValid w
  · simp [advisory, ok]
  · by_cases t0 : tag = 0
    · subst t0
      obtain ⟨r, st, ok'⟩ := advisory_open id ok deadline
      have r' : advisory id w deadline 0 x = ⟨id, 0, ⟨1, w.issued, w.earliest⟩, 0⟩ := by
        simp [advisory, ok]
      rw [r']
      exact ⟨rfl, by simp, fun n => absurd rfl n,
        fun _ => ⟨ok', fun _ => ⟨st, rfl⟩, fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩⟩
    · by_cases t1 : tag = 1
      · subst t1
        obtain ⟨i, c, s', st, ok'⟩ := advisory_issue id ok deadline x
        exact ⟨i, by simp [c], fun n => absurd c n,
          fun _ => ⟨ok', fun h => absurd h (by decide), fun _ => ⟨st, s'⟩,
            fun h => absurd h (by decide)⟩⟩
      · by_cases t2 : tag = 2
        · subst t2
          rw [advisory_query id ok deadline x]
          exact ⟨rfl, by simp, fun n => absurd rfl n,
            fun _ => ⟨ok, fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun _ => ⟨rfl, rfl⟩⟩⟩
        · have big : 2 < tag := (two_lt_iff tag).mpr ⟨t0, t1, t2⟩
          simp [advisory, ok, t0, t1, t2, big]

/-- The words of a request's flags: inform due, deny due, may advise, improper advisory, and
own-risk advisory, for a dependency whose disordered word is `d`. -/
def pilotFlagWords (w : PilotWords) (d : UInt64) : List UInt64 :=
  [bit (w.stage == 1), bit (w.stage == 3), bit (d == 0 && decide (6 ≤ w.stage)), w.improper,
    w.ownRisk]

theorem pilot_raw (id : UInt64) (w : PilotWords) (d tag : UInt64) :
    (pilot id w d tag).id = id ∧
      (pilot id w d tag).code =
        (if pilotValid w = true ∧ isFlag d = true then (if 8 < tag then 1 else 0) else 2) ∧
      ((pilot id w d tag).code ≠ 0 → (pilot id w d tag).words = w ∧
        [(pilot id w d tag).inform, (pilot id w d tag).deny, (pilot id w d tag).may,
          (pilot id w d tag).improper, (pilot id w d tag).ownRisk] = [0, 0, 0, 0, 0]) ∧
      ((pilot id w d tag).code = 0 → pilotValid (pilot id w d tag).words = true ∧
        (tag ≤ 6 → ∀ c : CondState, c.disordered = flag d →
          (pilot id w d tag).words.state = w.state.step c (pilotStepOf tag)) ∧
        (tag = 7 → (pilot id w d tag).words.state = w.state.restart) ∧
        (tag = 8 → (pilot id w d tag).words = w) ∧
        ∀ c : CondState, c.disordered = flag d →
          [(pilot id w d tag).inform, (pilot id w d tag).deny, (pilot id w d tag).may,
            (pilot id w d tag).improper, (pilot id w d tag).ownRisk] =
          [bit (pilot id w d tag).words.state.informDue, bit (pilot id w d tag).words.state.denyDue,
            bit ((pilot id w d tag).words.state.mayAdvise c),
            bit (pilot id w d tag).words.state.improper,
            bit (pilot id w d tag).words.state.ownRisk]) := by
  by_cases ok : pilotValid w = true ∧ isFlag d = true
  · obtain ⟨okw, okd⟩ := ok
    rw [ite_eq_left ⟨okw, okd⟩]
    by_cases le : tag ≤ 8
    · rw [pilot_reply id okw okd le, ite_eq_right (UInt64.not_lt.mpr le)]
      have valid : pilotValid (pilotStep w d tag) = true := by
        by_cases six : tag ≤ 6
        · rw [← pilotTag_of six]
          exact (pilot_step okw okd ⟨0, true, flag d⟩ rfl _).2
        · by_cases seven : tag = 7
          · rw [seven]
            exact (pilot_restart okw d).2
          · have : tag = 8 := by
              have a := UInt64.le_iff_toNat_le.mp le
              have b : ¬ tag.toNat ≤ 6 := fun x => six (UInt64.le_iff_toNat_le.mpr x)
              have c : tag.toNat ≠ 7 := fun x => seven (UInt64.toNat_inj.mp (by simpa using x))
              simp only [UInt64.reduceToNat] at a b
              exact UInt64.toNat_inj.mp (by simp only [UInt64.reduceToNat]; omega)
            rw [this, pilot_query]
            exact okw
      refine ⟨rfl, rfl, fun n => absurd rfl n, fun _ => ⟨valid, fun six c cd => ?_,
        fun seven => ?_, fun eight => ?_, fun c cd => ?_⟩⟩
      · have st := (pilot_step okw okd c cd (pilotStepOf tag)).1
        rw [pilotTag_of six] at st
        exact st
      · rw [seven]
        exact (pilot_restart okw d).1
      · rw [eight, pilot_query]
      · obtain ⟨a, b, m, i, o⟩ := pilot_flags valid okd c cd
        simp only [a, b, m, ← i, ← o]
    · have big : 8 < tag := UInt64.not_le.mp le
      simp [pilot, okw, okd, le, big]
  · rw [ite_eq_right ok]
    have bad : (pilotValid w && isFlag d) = false := by simpa using ok
    simp [pilot, bad]

/-! The host's tables. -/

/-- The words that the host stores for each key, `none` for a key without stored words. -/
structure Host where
  conds : UInt64 → Option CondWords
  rows : Row UInt64 → Option RowWords
  notices : Notice UInt64 → Option NoticeWords
  advisories : Advisory UInt64 → Option AdvisoryWords
  pilots : Request UInt64 → Option PilotWords

def Host.empty : Host :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

def Host.cond (H : Host) (c : UInt64) : CondWords := (H.conds c).getD ⟨0, 0, 0, 0⟩

/-- A row without stored words starts unsettled exactly when its condition's `ever` word
is 1. -/
def Host.row (H : Host) (ρ : Row UInt64) : RowWords :=
  (H.rows ρ).getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, (H.cond ρ.condition).ever⟩

def Host.notice (H : Host) (n : Notice UInt64) : NoticeWords :=
  (H.notices n).getD ⟨0, 0, 0, 0, 0, 0⟩

def Host.advisory (H : Host) (a : Advisory UInt64) : AdvisoryWords :=
  (H.advisories a).getD ⟨0, 0, 0⟩

def Host.pilot (H : Host) (p : Request UInt64) : PilotWords := (H.pilots p).getD ⟨0, 0, 0, 0⟩

/-- The tag and time word of an advisory step. -/
def advisoryTag : AdvisoryStep → UInt64 × UInt64
  | .opened => (0, 0)
  | .issued x => (1, x)

/-- The words that the host stores after the calls of one event.  A change stores the
condition's new words, the words of `disturb` for each stored row of the condition when the
reply's `disturb` word is 1, and the words of `pilot` with tag 7 for each stored request bound
to the condition.  A query stores nothing. -/
def Host.apply (H : Host) : Event UInt64 → Host
  | .change c v =>
    let out := Conditions.condition 0 0 (H.cond c) v
    { H with
      conds := fun d => if d = c then some out.words else H.conds d
      rows := fun σ =>
        if σ.condition = c ∧ out.disturb = 1 then
          (H.rows σ).map fun w => (Conditions.disturb 0 w).words
        else H.rows σ
      pilots := fun q =>
        if q.condition = c then
          (H.pilots q).map fun w => (Conditions.pilot 0 w out.words.disordered 7).words
        else H.pilots q }
  | .recover c v =>
    { H with conds := fun d =>
        if d = c then some (Conditions.condition 0 1 (H.cond c) v).words else H.conds d }
  | .report ρ r =>
    { H with rows := fun σ =>
        if σ = ρ then
          some (Conditions.report 0 (H.cond ρ.condition) (H.row ρ) (reportWords r)).words
        else H.rows σ }
  | .query _ _ => H
  | .notice n s =>
    { H with notices := fun m =>
        if m = n then some (Conditions.notice 0 (H.notice n) (bit n.authoritative) (bit n.military)
          (noticeTag s)).words
        else H.notices m }
  | .advisory a s =>
    { H with advisories := fun x =>
        if x = a then some (Conditions.advisory 0 (H.advisory a) a.deadline (advisoryTag s).1
          (advisoryTag s).2).words
        else H.advisories x }
  | .pilot p s =>
    { H with pilots := fun q =>
        if q = p then
          some (Conditions.pilot 0 (H.pilot p) (H.cond p.condition).disordered (pilotTag s)).words
        else H.pilots q }

/-- The host's words are valid and decode to the checker's states in the book `b`. -/
structure Host.Models (H : Host) (b : Book UInt64) : Prop where
  conds : ∀ c, condValid (H.cond c) = true ∧ (H.cond c).state = b.conditions c
  rows : ∀ ρ, rowValid (H.row ρ) = true ∧ (H.row ρ).state = b.rows ρ
  notices : ∀ n, noticeValid (H.notice n) = true ∧ (H.notice n).state = b.notices n
  advisories : ∀ a, advisoryValid (H.advisory a) = true ∧ (H.advisory a).state = b.advisories a
  pilots : ∀ p, pilotValid (H.pilot p) = true ∧ (H.pilot p).state = b.pilots p

/-- The host's words are valid and decode to the checker's states after the history `h`. -/
def Host.Represents (H : Host) (h : List (Event UInt64)) : Prop := H.Models (run h)

theorem represents_empty : Host.empty.Represents [] := by
  refine ⟨fun c => ⟨rfl, rfl⟩, fun ρ => ⟨rfl, rfl⟩, fun n => ⟨rfl, rfl⟩, fun a => ⟨rfl, rfl⟩,
    fun p => ⟨rfl, rfl⟩⟩

theorem condition_words (id tag : UInt64) (w : CondWords) (v : UInt64) :
    (condition id tag w v).words = (condition 0 tag w v).words ∧
      (condition id tag w v).disturb = (condition 0 tag w v).disturb := by
  unfold condition
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem report_words_id (id : UInt64) (c : CondWords) (s : RowWords) (x : ReportWords) :
    (report id c s x).words = (report 0 c s x).words := by
  unfold report
  repeat' split
  all_goals rfl

theorem disturb_words (id : UInt64) (s : RowWords) :
    (disturb id s).words = (disturb 0 s).words := by
  unfold disturb
  split <;> rfl

theorem notice_words (id : UInt64) (w : NoticeWords) (au mi tag : UInt64) :
    (notice id w au mi tag).words = (notice 0 w au mi tag).words := by
  unfold notice
  repeat' split
  all_goals rfl

theorem advisory_words (id : UInt64) (w : AdvisoryWords) (deadline tag x : UInt64) :
    (advisory id w deadline tag x).words = (advisory 0 w deadline tag x).words := by
  unfold advisory
  repeat' split
  all_goals rfl

theorem pilot_words (id : UInt64) (w : PilotWords) (d tag : UInt64) :
    (pilot id w d tag).words = (pilot 0 w d tag).words := by
  unfold pilot
  repeat' split
  all_goals rfl

theorem run_step (h : List (Event UInt64)) (e : Event UInt64) :
    run (h ++ [e]) = (run h).step e := run_concat h e

theorem change_cond (H : Host) (c v d : UInt64) :
    (H.apply (.change c v)).cond d =
      if d = c then (condition 0 0 (H.cond c) v).words else H.cond d := by
  by_cases same : d = c <;> simp [Host.cond, Host.apply, same]

/-- After a change, a row's words are its `disturb` words when the reply's `disturb` word is 1
and the row depends on the condition, stored or not. -/
theorem change_row {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c v : UInt64)
    (σ : Row UInt64) :
    (H.apply (.change c v)).row σ =
      if σ.condition = c ∧ (condition 0 0 (H.cond c) v).disturb = 1 then
        (disturb 0 (H.row σ)).words
      else H.row σ := by
  have okc := (rep.conds c).1
  obtain ⟨_, _, _, _, dist, ever⟩ := condition_change 0 v okc
  have rows : (H.apply (.change c v)).rows σ =
      if σ.condition = c ∧ (condition 0 0 (H.cond c) v).disturb = 1 then
        (H.rows σ).map fun w => (disturb 0 w).words
      else H.rows σ := rfl
  unfold Host.row
  rw [rows, change_cond]
  by_cases same : σ.condition = c
  · subst same
    simp only [↓reduceIte, true_and]
    cases stored : H.rows σ with
    | some w => by_cases d : (condition 0 0 (H.cond σ.condition) v).disturb = 1 <;> simp [d]
    | none =>
      simp only [Option.map_none, ite_self, Option.getD_none]
      rw [ever, dist]
      have fl : isFlag (H.cond σ.condition).ever = true := by
        simp only [condValid, Bool.and_eq_true] at okc
        exact okc.2
      by_cases up : (H.cond σ.condition).version < v
      · have zero : bit false = 0 := rfl
        simp [up, bit_flag fl, zero]
      · simp [up, bit, disturb, rowValid, fl]
  · simp [same]

theorem change_pilot {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c v : UInt64)
    (q : Request UInt64) :
    (H.apply (.change c v)).pilot q =
      if q.condition = c then
        (pilot 0 (H.pilot q) (condition 0 0 (H.cond c) v).words.disordered 7).words
      else H.pilot q := by
  simp only [Host.pilot, Host.apply]
  by_cases same : q.condition = c
  · cases stored : H.pilots q with
    | some w => simp [same]
    | none =>
      have okd := (condition_change 0 v (rep.conds c).1).2.2.2.1
      simp only [condValid, Bool.and_eq_true] at okd
      simp [same, pilot, pilotValid, okd.1.2, pilotStep]
  · simp [same]

theorem report_row (H : Host) (ρ : Row UInt64) (r : Report) :
    (H.apply (.report ρ r)).row ρ =
      (report 0 (H.cond ρ.condition) (H.row ρ) (reportWords r)).words := by
  simp [Host.row, Host.apply]

theorem notice_stored (H : Host) (n : Notice UInt64) (s : NoticeStep) :
    (H.apply (.notice n s)).notice n =
      (notice 0 (H.notice n) (bit n.authoritative) (bit n.military) (noticeTag s)).words := by
  simp [Host.notice, Host.apply]

theorem advisory_stored (H : Host) (a : Advisory UInt64) (s : AdvisoryStep) :
    (H.apply (.advisory a s)).advisory a =
      (advisory 0 (H.advisory a) a.deadline (advisoryTag s).1 (advisoryTag s).2).words := by
  simp [Host.advisory, Host.apply]

theorem pilot_stored (H : Host) (p : Request UInt64) (s : PilotStep) :
    (H.apply (.pilot p s)).pilot p =
      (pilot 0 (H.pilot p) (H.cond p.condition).disordered (pilotTag s)).words := by
  simp [Host.pilot, Host.apply]

theorem Host.Represents.step {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (e : Event UInt64) : (H.apply e).Represents (h ++ [e]) := by
  unfold Host.Represents
  rw [run_step]
  cases e with
  | change c v =>
    obtain ⟨_, _, st, ok, dist, _⟩ := condition_change 0 v (rep.conds c).1
    have ver : (H.cond c).version = ((run h).conditions c).version := by
      rw [← (rep.conds c).2]
      rfl
    refine ⟨fun d => ?_, fun σ => ?_, fun n => rep.notices n, fun a => rep.advisories a,
      fun q => ?_⟩
    · rw [change_cond]
      simp only [Book.step]
      by_cases same : d = c
      · subst same
        simp only [↓reduceIte]
        exact ⟨ok, by rw [st, (rep.conds d).2]⟩
      · simp only [same, ↓reduceIte]
        exact rep.conds d
    · rw [change_row rep c v σ]
      simp only [Book.step]
      have iff : (σ.condition = c ∧ (condition 0 0 (H.cond c) v).disturb = 1) ↔
          (σ.condition = c ∧ ¬ ((run h).conditions c).version < v) := by
        rw [dist, ← ver]
        by_cases up : (H.cond c).version < v <;> simp [up, bit]
      by_cases dd : σ.condition = c ∧ (condition 0 0 (H.cond c) v).disturb = 1
      · rw [ite_eq_left dd, ite_eq_left (iff.mp dd)]
        obtain ⟨_, _, ds, dv⟩ := disturb_step 0 (rep.rows σ).1
        exact ⟨dv, by rw [ds, (rep.rows σ).2]⟩
      · rw [ite_eq_right dd, ite_eq_right fun x => dd (iff.mpr x)]
        exact rep.rows σ
    · rw [change_pilot rep c v q]
      simp only [Book.step]
      by_cases same : q.condition = c
      · rw [ite_eq_left same, ite_eq_left same]
        have okd : isFlag (condition 0 0 (H.cond c) v).words.disordered = true := by
          simp only [condValid, Bool.and_eq_true] at ok
          exact ok.1.2
        obtain ⟨st', ok'⟩ :=
          pilot_restart (rep.pilots q).1 (condition 0 0 (H.cond c) v).words.disordered
        rw [pilot_reply 0 (rep.pilots q).1 okd (by decide)]
        exact ⟨ok', by rw [st', (rep.pilots q).2]⟩
      · rw [ite_eq_right same, ite_eq_right same]
        exact rep.pilots q
  | recover c v =>
    obtain ⟨_, _, st, ok, ever⟩ := condition_recover 0 v (rep.conds c).1
    have cond : ∀ d, (H.apply (.recover c v)).cond d =
        if d = c then (condition 0 1 (H.cond c) v).words else H.cond d := by
      intro d
      by_cases same : d = c <;> simp [Host.cond, Host.apply, same]
    refine ⟨fun d => ?_, fun σ => ?_, fun n => rep.notices n, fun a => rep.advisories a,
      fun q => rep.pilots q⟩
    · rw [cond d]
      simp only [Book.step]
      by_cases same : d = c
      · subst same
        simp only [↓reduceIte]
        exact ⟨ok, by rw [st, (rep.conds d).2]⟩
      · simp only [same, ↓reduceIte]
        exact rep.conds d
    · have row : (H.apply (.recover c v)).row σ = H.row σ := by
        simp only [Host.row]
        rw [cond σ.condition]
        by_cases same : σ.condition = c
        · rw [ite_eq_left same, same, ever]
          rfl
        · rw [ite_eq_right same]
          rfl
      rw [row]
      exact rep.rows σ
  | report ρ r =>
    have row : ∀ σ, (H.apply (.report ρ r)).row σ =
        if σ = ρ then (report 0 (H.cond ρ.condition) (H.row ρ) (reportWords r)).words
        else H.row σ := by
      intro σ
      by_cases same : σ = ρ <;> simp [Host.row, Host.apply, Host.cond, same]
    refine ⟨fun d => rep.conds d, fun σ => ?_, fun n => rep.notices n, fun a => rep.advisories a,
      fun q => rep.pilots q⟩
    rw [row σ]
    simp only [Book.step]
    by_cases same : σ = ρ
    · subst same
      simp only [↓reduceIte]
      obtain ⟨_, _, st, ok⟩ := report_step (x := reportWords r) 0 (rep.conds σ.condition).1
        (rep.rows σ).1 (outcomeWord_le r.outcome)
      refine ⟨ok, ?_⟩
      rw [st, (rep.rows σ).2, (rep.conds σ.condition).2, report_words]
    · simp only [same, ↓reduceIte]
      exact rep.rows σ
  | query ρ t =>
    exact ⟨rep.conds, rep.rows, rep.notices, rep.advisories, rep.pilots⟩
  | notice n s =>
    refine ⟨fun d => rep.conds d, fun σ => rep.rows σ, fun m => ?_, fun a => rep.advisories a,
      fun q => rep.pilots q⟩
    have notice' : (H.apply (.notice n s)).notice m = if m = n then
        (Conditions.notice 0 (H.notice n) (bit n.authoritative) (bit n.military)
          (noticeTag s)).words
        else H.notice m := by
      by_cases same : m = n <;> simp [Host.notice, Host.apply, same]
    rw [notice']
    simp only [Book.step]
    by_cases same : m = n
    · subst same
      simp only [↓reduceIte]
      have ok := (rep.notices m).1
      rw [notice_reply 0 ok _ _ (noticeTag_le s)]
      obtain ⟨st, ok'⟩ := notice_step _ ok s
      exact ⟨ok', by rw [st, (rep.notices m).2]⟩
    · simp only [same, ↓reduceIte]
      exact rep.notices m
  | advisory a s =>
    refine ⟨fun d => rep.conds d, fun σ => rep.rows σ, fun n => rep.notices n, fun x => ?_,
      fun q => rep.pilots q⟩
    have advisory' : (H.apply (.advisory a s)).advisory x = if x = a then
        (Conditions.advisory 0 (H.advisory a) a.deadline (advisoryTag s).1
          (advisoryTag s).2).words
        else H.advisory x := by
      by_cases same : x = a <;> simp [Host.advisory, Host.apply, same]
    rw [advisory']
    simp only [Book.step]
    by_cases same : x = a
    · subst same
      simp only [↓reduceIte]
      have ok := (rep.advisories x).1
      cases s with
      | opened =>
        obtain ⟨reply, st, ok'⟩ := advisory_open 0 ok x.deadline
        simp only [advisoryTag]
        rw [reply]
        exact ⟨ok', by rw [st, (rep.advisories x).2]⟩
      | issued y =>
        obtain ⟨_, _, _, st, ok'⟩ := advisory_issue 0 ok x.deadline y
        simp only [advisoryTag]
        exact ⟨ok', by rw [st, (rep.advisories x).2]⟩
    · simp only [same, ↓reduceIte]
      exact rep.advisories x
  | pilot p s =>
    refine ⟨fun d => rep.conds d, fun σ => rep.rows σ, fun n => rep.notices n,
      fun a => rep.advisories a, fun q => ?_⟩
    have pilot' : (H.apply (.pilot p s)).pilot q = if q = p then
        (Conditions.pilot 0 (H.pilot p) (H.cond p.condition).disordered (pilotTag s)).words
        else H.pilot q := by
      by_cases same : q = p <;> simp [Host.pilot, Host.apply, same]
    rw [pilot']
    simp only [Book.step]
    by_cases same : q = p
    · subst same
      simp only [↓reduceIte]
      have ok := (rep.pilots q).1
      have okc := (rep.conds q.condition).1
      have okd : isFlag (H.cond q.condition).disordered = true := by
        simp only [condValid, Bool.and_eq_true] at okc
        exact okc.1.2
      rw [pilot_reply 0 ok okd (pilotTag_le' s)]
      obtain ⟨st, ok'⟩ := pilot_step ok okd ((run h).conditions q.condition)
        (by rw [← (rep.conds q.condition).2]; rfl) s
      exact ⟨ok', by rw [st, (rep.pilots q).2]⟩
    · simp only [same, ↓reduceIte]
      exact rep.pilots q

/-- The words after every history, from the empty table. -/
def Host.ofHistory (h : List (Event UInt64)) : Host := h.foldl Host.apply Host.empty

theorem represents_history (h : List (Event UInt64)) : (Host.ofHistory h).Represents h := by
  induction h using Issued.concat_induction with
  | nil => exact represents_empty
  | concat h e ih =>
    simp only [Host.ofHistory, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    exact ih.step e

/-! The represented words answer the specification. -/

/-- The duty words of a notice after the history `h`: copy, confirmation, relay, and NOTAM. -/
def noticeDuties (h : List (Event UInt64)) (n : Notice UInt64) : List UInt64 :=
  [ind (CopyDue h n), ind (ConfirmDue h n), ind (RelayDue h n), ind (NotamDue h n)]

/-- The words of a pilot request after the history `h`: inform due, deny due, may advise,
improper advisory, and own-risk advisory. -/
def pilotDuties (h : List (Event UInt64)) (p : Request UInt64) : List UInt64 :=
  [ind (InformDue h p), ind (DenyDue h p), ind (MayAdvise h p), ind (Improper h p),
    ind (OwnRisk h p)]

theorem cond_spec {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (c : UInt64) :
    (H.cond c).version = version h c ∧ (H.cond c).pending = ind (¬ Recovered h c) ∧
      (H.cond c).disordered = ind (Disordered h c) := by
  obtain ⟨ok, st⟩ := rep.conds c
  have crep := (run_represents h).conditions c
  rw [← st] at crep
  obtain ⟨p, d, _⟩ := condValid_cases ok
  refine ⟨crep.version, ?_, ?_⟩
  · have r := crep.recovered
    simp only [CondWords.state, condState] at r
    rcases p with e | e <;> rw [e] at r ⊢ <;> by_cases q : Recovered h c <;> simp_all [ind]
  · have r := crep.disordered
    simp only [CondWords.state, condState] at r
    rcases d with e | e <;> rw [e] at r ⊢ <;> by_cases q : Disordered h c <;> simp_all [ind]

theorem status_holds {H : Host} {h : List (Event UInt64)} (rep : H.Represents h) (ρ : Row UInt64)
    (t : UInt64) :
    (H.row ρ).state.status (H.cond ρ.condition).state t = (run h).status ρ t ∧
      ∀ st, Holds h ρ t st ↔ st = (run h).status ρ t := by
  have eq : (H.row ρ).state.status (H.cond ρ.condition).state t = (run h).status ρ t := by
    rw [(rep.rows ρ).2, (rep.conds ρ.condition).2]
    rfl
  exact ⟨eq, fun st => by rw [← status_spec h ρ t st, eq_comm]⟩

theorem notice_holds {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (n : Notice UInt64) : duesWords ((H.notice n).state.dues n) = noticeDuties h n := by
  rw [(rep.notices n).2]
  obtain ⟨a, b, c, d⟩ := dues_spec h n
  simp only [duesWords, noticeDuties, bit_ind a, bit_ind b, bit_ind c, bit_ind d]

theorem notice_flags {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (n : Notice UInt64) :
    [bit ((H.notice n).received == 1 && (H.notice n).copied == 0),
      bit ((H.notice n).received == 1 && bit n.authoritative == 0 && bit n.military == 0 &&
        (H.notice n).confirmed == 0),
      bit ((H.notice n).received == 1 && (H.notice n).relayed == 0),
      bit ((H.notice n).unreachable == 1 && (H.notice n).notam == 0)] = noticeDuties h n := by
  obtain ⟨a, b, c, d⟩ := notice_dues n (H.notice n) (rep.notices n).1
  rw [a, b, c, d, ← notice_holds rep n]
  rfl

theorem advisory_holds {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (a : Advisory UInt64) (t : UInt64) :
    ∀ st, AdvisoryHolds h a t st ↔ st = (H.advisory a).state.status a.deadline t := by
  intro st
  rw [(rep.advisories a).2, ← advisory_spec h a t st, eq_comm]

theorem pilot_holds {H : Host} {h : List (Event UInt64)} (rep : H.Represents h)
    (p : Request UInt64) :
    pilotFlagWords (H.pilot p) (H.cond p.condition).disordered = pilotDuties h p := by
  have cd : ((run h).conditions p.condition).disordered = flag (H.cond p.condition).disordered := by
    rw [← (rep.conds p.condition).2]
    rfl
  have okd : isFlag (H.cond p.condition).disordered = true := by
    have ok := (rep.conds p.condition).1
    simp only [condValid, Bool.and_eq_true] at ok
    exact ok.1.2
  obtain ⟨a, b, m, i, o⟩ := pilot_flags (rep.pilots p).1 okd _ cd
  obtain ⟨sa, sb, sm, si, so⟩ := pilot_spec h p
  simp only [pilotFlagWords, pilotDuties, a, b, m, i, o, (rep.pilots p).2]
  rw [bit_ind sa, bit_ind sb, bit_ind (b := ((run h).pilots p).mayAdvise _) sm, bit_ind si,
    bit_ind so]

/-- The decision word of a decision: 1 eligible, 2 refused, and 3 withheld. -/
theorem decision_holds (h : List (Event UInt64)) (a : Authorization UInt64) (t : UInt64) :
    ((a.required.map fun ρ => (run h).status ρ t).foldl
        (fun acc st => (decision 0 acc st.code).2) 1) = decisionCode ((run h).decision a t) ∧
      ∀ d, Decides h a t d ↔ d = (run h).decision a t := by
  refine ⟨?_, fun d => by rw [← decision_spec h a t d, eq_comm]⟩
  rw [decision_fold 0]
  unfold Book.decision
  simp only [List.any_map, List.all_map, Function.comp_def]
  repeat' split
  all_goals rfl

end Demos.ATC.Conditions
