module

public import Demos.ATC.TowerExport

@[expose] public section

/-! The reservation console over the tower module: the host discipline by which a console turns
ordinary commands, reservation attempts, and release attempts into the tower host's commands,
and its theorems over the existing calls of `atcTower.wasm`.

## Inputs

An input is an ordinary command of `Demos.ATC.Tower.Command`, which excludes a bare proposed
grant, recorded grant, or release, an attempt to reserve the runway for a movement, or an
attempt to release the movement.  Each attempt carries the answer of an external
eligibility test for that attempt.

* An ordinary command is sent as it is.
* An attempt sends a proposed grant, and then the grant exactly when the tower's reply grants,
  its granted word being 1, and the external test passes.
* A release attempt sends the release of its movement exactly when the external test approves,
  the stored recovered word is 1, and the occupied word of `survey` on the movement's own stored
  slot, from zeros and with the movement's own runway words, is 0: no open duty of that
  movement.  Otherwise it sends nothing.  The rule does not ask whether the movement holds a
  grant: a release of a movement without a grant is recorded and changes no grant
  (`release_without_grant`).

The console keeps the host's words and every command that it sent, and the record is the list
of the tower events of every command sent.  Every ordinary command and every proposed grant
stays in the record whatever the answers (`observed_kept`).  Episodes are finite: an episode is
one finite input list from empty words, the host keeps every stored movement to its end
(`keys_kept`), and a reported movement stays relevant across closures, as the tower
specification states.

The console establishes `Demos.ATC.Tower.GrantsFollow` of its records (`follows`) and does not
assume it.  Its records do not meet `Demos.ATC.Tower.GrantsRecorded` in general: a passing
proposed grant that the external test refuses stays without its grant (`both_outcomes`).

## The external test

The external test covers freshness, the roster, evidence from independent sources, prior grants
or duties, and the authorization of a release.  Its proofs are elsewhere, and here its answer for
each attempt is an input.  The theorems assume nothing about these answers: they hold for every
answer of every attempt, whether or not the answers are correct, consistent with each other, or
related to the tower's state.  The external answer can only withhold: a grant needs the tower's
reply as well, and a release needs current recovery and no open duty.  What the external test
establishes when it passes is not part of these theorems.

## Host conditions

The theorems hold for every input list.  What the record says about the airport rests on the
conditions of the tower modules, which the console does not check: the ordinary commands carry
the airport's events once each, in the order in which they occurred and from the sources that
`Demos.ATC.TowerSpec` names, the host binds each movement to one binding, and each
reconciliation's list is the controller's complete list.  What a recovered authority says about
all traffic also needs `Demos.ATC.Tower.RecordComplete` of the record. -/

namespace Demos.ATC.Reserve

open Wasm LeanExe.Pipeline
open Tower
open Issued (Binding Visit)

/-- A command other than a bare proposed grant, recorded grant, or release. -/
def ordinary : Command → Bool
  | .request _ | .grant _ | .release _ => false
  | _ => true

/-- An input of the console, with the external test's answer for each attempt. -/
inductive Input where
  | command (c : Command) (ordinary : ordinary c = true)
  | attempt (b : Binding) (pass : Bool)
  | release (b : Binding) (pass : Bool)

/-! The console's word tests. -/

/-- A grant: the reply's granted word is 1 and the external test passes. -/
def admits (granted : UInt64) (pass : Bool) : Bool := granted == 1 && pass

/-- A release: the external test approves, the recovered word is 1, and the occupied word is
0. -/
def frees (pass : Bool) (recovered occupied : UInt64) : Bool :=
  pass && recovered == 1 && occupied == 0

/-- The granted word of the tower's reply to a proposed grant for the binding. -/
def grantedWord (H : Host) (b : Binding) : UInt64 := (H.answer b).granted

/-- The reply of `survey` on the binding's own stored slot, from zeros, with its own runway
words. -/
def own (H : Host) (b : Binding) : SurveyReply :=
  survey 0 0 0 0 (H.slots b) b.airport b.strip b.airport b.strip

/-- The occupied word of the survey of the binding's own slot. -/
def dutyWord (H : Host) (b : Binding) : UInt64 := (own H b).occupied

/-- The commands that the console sends for one input on the host's words. -/
def Input.commands (H : Host) : Input → List Command
  | .command c _ => [c]
  | .attempt b pass => .request b :: if admits (grantedWord H b) pass then [.grant b] else []
  | .release b pass => if frees pass H.recovered (dutyWord H b) then [.release b] else []

/-- One input: the host applies the commands sent, and the console keeps them. -/
def advance (st : Host × List Command) (i : Input) : Host × List Command :=
  ((i.commands st.1).foldl Host.apply st.1, st.2 ++ i.commands st.1)

/-- The console after a list of inputs from empty words. -/
def console (inputs : List Input) : Host × List Command := inputs.foldl advance (Host.empty, [])

/-- The record: the tower events of the commands sent. -/
def record (inputs : List Input) : List (Tower.Event UInt64) :=
  (console inputs).2.map Command.event

/-- The commands of one input after the history `h`, by the specification. -/
def Input.expected (h : List (Tower.Event UInt64)) : Input → List Command
  | .command c _ => [c]
  | .attempt b pass => .request b :: if Grant h b.visit ∧ pass = true then [.grant b] else []
  | .release b pass =>
    if pass = true ∧ Recovered h ∧ ¬ Obligated h b.visit then [.release b] else []

/-! The console's words are the run of its commands. -/

theorem console_concat (inputs : List Input) (i : Input) :
    console (inputs ++ [i]) = advance (console inputs) i := by
  simp [console, List.foldl_append]

theorem console_run (inputs : List Input) : (console inputs).1 = Host.run (console inputs).2 := by
  induction inputs using Issued.concat_induction with
  | nil => rfl
  | concat inputs i ih =>
    rw [console_concat]
    simp only [advance, Host.run, List.foldl_append]
    rw [ih]
    rfl

/-- The console's words represent the record after every input list. -/
theorem represents (inputs : List Input) : (console inputs).1.Represents (record inputs) := by
  rw [console_run]
  exact represents_run _

theorem keys_apply (cs : List Command) (H : Host) :
    ∃ rest, (cs.foldl Host.apply H).keys = H.keys ++ rest := by
  induction cs generalizing H with
  | nil => exact ⟨[], by simp⟩
  | cons c cs ih =>
    obtain ⟨rest, eq⟩ := ih (H.apply c)
    exact ⟨H.fresh c.newKeys ++ rest, by rw [List.foldl_cons, eq]; simp [Host.apply]⟩

/-- The host keeps every stored binding to the end of the episode: the stored bindings after a
list of inputs begin every later list of stored bindings. -/
theorem keys_kept (inputs more : List Input) :
    ∃ rest, (console (inputs ++ more)).1.keys = (console inputs).1.keys ++ rest := by
  induction more using Issued.concat_induction with
  | nil => exact ⟨[], by simp⟩
  | concat more i ih =>
    obtain ⟨rest, eq⟩ := ih
    rw [← List.append_assoc, console_concat]
    obtain ⟨more', eq'⟩ := keys_apply (i.commands (console (inputs ++ more)).1)
      (console (inputs ++ more)).1
    exact ⟨rest ++ more', by simp only [advance]; rw [eq', eq, List.append_assoc]⟩

/-! The word tests and the history conditions. -/

theorem bit_one (p : Prop) [Decidable p] : bit (decide p) = 1 ↔ p := by
  by_cases q : p <;> simp [q, bit]

theorem bit_zero (p : Prop) [Decidable p] : bit (decide p) = 0 ↔ ¬ p := by
  by_cases q : p <;> simp [q, bit]

theorem granted_spec {H : Host} {h : List (Tower.Event UInt64)} (rep : H.Represents h)
    (b : Binding) : grantedWord H b = bit (decide (Grant h b.visit)) := by
  unfold grantedWord
  rw [answer_spec rep b]
  show bit ((Tower.run h).grant b.visit) = _
  congr 1
  rw [Bool.eq_iff_iff, grant_spec, decide_eq_true_iff]

theorem recovered_spec {H : Host} {h : List (Tower.Event UInt64)} (rep : H.Represents h) :
    H.recovered = bit (decide (Recovered h)) := by
  rw [rep.recovered]
  congr 1
  rw [Bool.eq_iff_iff, (run_represents h).recovered, decide_eq_true_iff]

theorem duty_spec {H : Host} {h : List (Tower.Event UInt64)} (rep : H.Represents h)
    (b : Binding) : dutyWord H b = bit (decide (Obligated h b.visit)) := by
  have e := survey_step 0 false false false (rep.valid b) b b
  have zero : bit false = 0 := rfl
  rw [zero] at e
  unfold dutyWord own
  rw [e]
  simp only [Bool.false_or, decide_true, Bool.true_and]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact (slot_means rep b).2.1

/-- On words that represent a history, the console sends the commands that the specification
gives. -/
theorem commands_spec {H : Host} {h : List (Tower.Event UInt64)} (rep : H.Represents h)
    (i : Input) : i.commands H = i.expected h := by
  cases i with
  | command c o => rfl
  | attempt b pass =>
    simp only [Input.commands, Input.expected, admits, granted_spec rep]
    by_cases g : Grant h b.visit <;> cases pass <;> simp [g, bit]
  | release b pass =>
    simp only [Input.commands, Input.expected, frees, recovered_spec rep, duty_spec rep]
    by_cases r : Recovered h <;> by_cases o : Obligated h b.visit <;> cases pass <;>
      simp [r, o, bit]

/-- After every input list from empty words, the console's next commands are the
specification's. -/
theorem console_step (inputs : List Input) (i : Input) :
    (console (inputs ++ [i])).2 = (console inputs).2 ++ i.expected (record inputs) := by
  rw [console_concat]
  simp only [advance]
  rw [commands_spec (represents inputs)]

theorem record_step (inputs : List Input) (i : Input) :
    record (inputs ++ [i]) = record inputs ++ (i.expected (record inputs)).map Command.event := by
  unfold record
  rw [console_step, List.map_append]
  rfl

/-- The record after a list of inputs is a prefix of the record after every longer list. -/
theorem record_prefix (inputs more : List Input) :
    ∃ rest, record (inputs ++ more) = record inputs ++ rest := by
  induction more using Issued.concat_induction with
  | nil => exact ⟨[], by simp⟩
  | concat more i ih =>
    obtain ⟨rest, eq⟩ := ih
    refine ⟨rest ++ (i.expected (record (inputs ++ more))).map Command.event, ?_⟩
    rw [← List.append_assoc, record_step, eq, List.append_assoc]

/-- The words that the console reads after every input list: the reply's granted word, the
recovered word, and the occupied word of the survey of the movement's own slot. -/
theorem words_spec (inputs : List Input) (b : Binding) :
    grantedWord (console inputs).1 b = bit (decide (Grant (record inputs) b.visit)) ∧
    (console inputs).1.recovered = bit (decide (Recovered (record inputs))) ∧
    dutyWord (console inputs).1 b = bit (decide (Obligated (record inputs) b.visit)) :=
  ⟨granted_spec (represents inputs) b, recovered_spec (represents inputs),
    duty_spec (represents inputs) b⟩

/-- The console's tests and the history conditions after every input list: it grants exactly
when the proposed grant passes and the external test passes, and it releases exactly when the
external test approves, the authority is recovered, and the movement has no open duty. -/
theorem tests_spec (inputs : List Input) (b : Binding) (pass : Bool) :
    (admits (grantedWord (console inputs).1 b) pass = true ↔
      Grant (record inputs) b.visit ∧ pass = true) ∧
    (frees pass (console inputs).1.recovered (dutyWord (console inputs).1 b) = true ↔
      pass = true ∧ Recovered (record inputs) ∧ ¬ Obligated (record inputs) b.visit) := by
  obtain ⟨g, r, d⟩ := words_spec inputs b
  rw [g, r, d]
  constructor
  · simp only [admits, Bool.and_eq_true, beq_iff_eq, bit_one]
  · simp only [frees, Bool.and_eq_true, beq_iff_eq, bit_one, bit_zero, and_assoc]

/-! The ledger. -/

theorem follows_append {h new : List (Tower.Event UInt64)} (g : GrantsFollow h)
    (ok : ∀ b v a, new = b ++ .grant v :: a → ∃ b', h ++ b = b' ++ [.request v] ∧ Grant b' v) :
    GrantsFollow (h ++ new) := by
  intro B v A eq
  rcases List.append_eq_append_iff.mp eq with ⟨m, hb, hm⟩ | ⟨c, hc, hd⟩
  · obtain ⟨b', e, pass⟩ := ok m v A hm
    exact ⟨b', hb.trans e, pass⟩
  · cases c with
    | nil =>
      simp only [List.append_nil] at hc
      obtain ⟨b', e, pass⟩ := ok [] v A (by simpa using hd.symm)
      rw [List.append_nil] at e
      exact ⟨b', hc ▸ e, pass⟩
    | cons x c =>
      simp only [List.cons_append, List.cons.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact g B v c hc

theorem ordinary_event {c : Command} (o : ordinary c = true) :
    (∀ v, c.event ≠ .grant v) ∧ (∀ v, c.event ≠ .release v) ∧ ∀ v, c.event ≠ .request v := by
  cases c <;> simp_all [ordinary, Command.event]

/-- A record that meets `GrantsFollow` still meets it after the commands of any input. -/
theorem expected_follows {h : List (Tower.Event UInt64)} (g : GrantsFollow h) (i : Input) :
    GrantsFollow (h ++ (i.expected h).map Command.event) := by
  apply follows_append g
  intro b v a eq
  cases i with
  | command c o =>
    simp only [Input.expected, List.map_cons, List.map_nil] at eq
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      exact absurd eq.1 ((ordinary_event o).1 v)
    | cons x b => simp at eq
  | attempt x pass =>
    by_cases t : Grant h x.visit ∧ pass = true
    · simp only [Input.expected, t, and_self, ↓reduceIte, List.map_cons, List.map_nil,
        Command.event] at eq
      cases b with
      | nil => simp at eq
      | cons y b =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, eq⟩ := eq
        cases b with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Event.grant.injEq] at eq
          obtain ⟨rfl, -⟩ := eq
          exact ⟨h, rfl, t.1⟩
        | cons z b => simp at eq
    · simp only [Input.expected, t, ↓reduceIte, List.map_cons, List.map_nil,
        Command.event] at eq
      cases b with
      | nil => simp at eq
      | cons y b => simp at eq
  | release x pass =>
    by_cases t : pass = true ∧ Recovered h ∧ ¬ Obligated h x.visit
    · simp only [Input.expected, t] at eq
      cases b with
      | nil => simp [Command.event] at eq
      | cons y b => simp at eq
    · simp only [Input.expected, t, ↓reduceIte, List.map_nil] at eq
      simp at eq

/-- Every record that the console generates from empty words meets `GrantsFollow`, whatever the
external answers, refusals included. -/
theorem follows (inputs : List Input) : GrantsFollow (record inputs) := by
  induction inputs using Issued.concat_induction with
  | nil =>
    intro b v a eq
    simp [record, console] at eq
  | concat inputs i ih =>
    rw [record_step]
    exact expected_follows ih i

/-- After every input list, the ledger holds at most one grant on each physical runway. -/
theorem exclusive (inputs : List Input) {v w : Visit UInt64}
    (gv : ActiveGrant (record inputs) v) (gw : ActiveGrant (record inputs) w)
    (same : v.runway = w.runway) : v = w :=
  ledger_exclusive (follows inputs) gv gw same

/-- After every input list, no two bindings of one physical runway hold a granted word 1 in the
console's words. -/
theorem exclusive_words (inputs : List Input) {b b' : Binding}
    (gb : ((console inputs).1.slots b).granted = 1)
    (gb' : ((console inputs).1.slots b').granted = 1)
    (same : b.visit.runway = b'.visit.runway) : b = b' := by
  rw [console_run] at gb gb'
  exact ledger_words _ (follows inputs) gb gb' same

theorem active_append {h new : List (Tower.Event UInt64)} {v : Visit UInt64}
    (held : ActiveGrant h v) (none : ∀ e ∈ new, e ≠ .release v) :
    ActiveGrant (h ++ new) v := by
  induction new using Issued.concat_induction with
  | nil => simpa using held
  | concat new e ih =>
    rw [← List.append_assoc, activeGrant_concat]
    exact .inr ⟨ih fun x m => none x (by simp [m]), none e (by simp)⟩

/-- A held grant stays through every input but a release attempt for its own movement: a
release of a different movement cannot remove it. -/
theorem held_kept (inputs : List Input) (i : Input) {v : Visit UInt64}
    (held : ActiveGrant (record inputs) v)
    (other : ∀ b pass, i = .release b pass → b.visit ≠ v) :
    ActiveGrant (record (inputs ++ [i])) v := by
  rw [record_step]
  refine active_append held fun e mem => ?_
  cases i with
  | command c o =>
    simp only [Input.expected, List.map_cons, List.map_nil, List.mem_singleton] at mem
    rw [mem]
    exact (ordinary_event o).2.1 v
  | attempt x pass =>
    simp only [Input.expected, List.map_cons, Command.event, List.mem_cons] at mem
    rcases mem with rfl | mem
    · simp
    · split at mem <;> simp_all [Command.event]
  | release x pass =>
    simp only [Input.expected] at mem
    split at mem
    · simp only [List.map_cons, List.map_nil, Command.event, List.mem_singleton] at mem
      rw [mem]
      exact fun e => other x pass rfl (Event.release.inj e)
    · simp at mem

/-- A release attempt for a movement without a grant changes no grant of any movement, whether
it records the release or not. -/
theorem release_without_grant (inputs : List Input) (b : Binding) (pass : Bool)
    (none : ¬ ActiveGrant (record inputs) b.visit) (v : Visit UInt64) :
    ActiveGrant (record (inputs ++ [.release b pass])) v ↔ ActiveGrant (record inputs) v := by
  rw [record_step]
  simp only [Input.expected]
  split
  · simp only [List.map_cons, List.map_nil, Command.event]
    rw [activeGrant_concat]
    constructor
    · rintro (e | ⟨held, -⟩)
      · cases e
      · exact held
    · intro held
      refine .inr ⟨held, fun e => ?_⟩
      cases e
      exact none held
  · simp

/-- A release attempt that the external test, the recovery, or an open duty refuses leaves the
console unchanged: its words and its record. -/
theorem release_refused (inputs : List Input) (b : Binding) (pass : Bool)
    (no : ¬ (pass = true ∧ Recovered (record inputs) ∧ ¬ Obligated (record inputs) b.visit)) :
    console (inputs ++ [.release b pass]) = console inputs := by
  rw [console_concat]
  simp only [advance]
  rw [commands_spec (represents inputs)]
  simp [Input.expected, no]

theorem duties_append {h new : List (Tower.Event UInt64)} (none : ∀ e ∈ new, ∀ x, e ≠ .move x)
    (u : Visit UInt64) : Obligated (h ++ new) u ↔ Obligated h u := by
  induction new using Issued.concat_induction with
  | nil => simp
  | concat new e ih =>
    rw [← List.append_assoc, nonmove_keeps _ e (none e (by simp)) u]
    exact ih fun x m => none x (by simp [m])

/-- Every open duty, and every absent one, stays through a reservation attempt and a release
attempt, granted, released, or refused. -/
theorem duties_kept (inputs : List Input) (i : Input) (k : ∀ c o, i ≠ .command c o)
    (u : Visit UInt64) : Obligated (record (inputs ++ [i])) u ↔ Obligated (record inputs) u := by
  rw [record_step]
  refine duties_append (fun e mem x => ?_) u
  cases i with
  | command c o => exact absurd rfl (k c o)
  | attempt y pass =>
    simp only [Input.expected, List.map_cons, Command.event, List.mem_cons] at mem
    rcases mem with rfl | mem
    · simp
    · split at mem <;> simp_all [Command.event]
  | release y pass =>
    simp only [Input.expected] at mem
    split at mem <;> simp_all [Command.event]

/-- A favorable reply with the external test passing and refusing: the first records the grant;
the second records only the proposed grant, so its record meets `GrantsFollow` and fails
`GrantsRecorded`. -/
theorem both_outcomes (inputs : List Input) (b : Binding)
    (favorable : Grant (record inputs) b.visit) :
    record (inputs ++ [.attempt b true]) = record inputs ++ [.request b.visit, .grant b.visit] ∧
    record (inputs ++ [.attempt b false]) = record inputs ++ [.request b.visit] ∧
    GrantsFollow (record (inputs ++ [.attempt b false])) ∧
    ¬ GrantsRecorded (record (inputs ++ [.attempt b false])) := by
  have yes : record (inputs ++ [.attempt b true]) =
      record inputs ++ [.request b.visit, .grant b.visit] := by
    rw [record_step]
    simp [Input.expected, favorable, Command.event]
  have no : record (inputs ++ [.attempt b false]) = record inputs ++ [.request b.visit] := by
    rw [record_step]
    simp [Input.expected, Command.event]
  refine ⟨yes, no, follows _, fun r => ?_⟩
  rw [no] at r
  obtain ⟨a', e⟩ := r.2 (record inputs) b.visit [] rfl favorable
  cases e

/-- An unfavorable reply records only the proposed grant, whatever the external test says. -/
theorem unfavorable (inputs : List Input) (b : Binding) (pass : Bool)
    (refused : ¬ Grant (record inputs) b.visit) :
    record (inputs ++ [.attempt b pass]) = record inputs ++ [.request b.visit] := by
  rw [record_step]
  simp [Input.expected, refused, Command.event]

/-- The events that the console observes for an input, whatever the answers: the command's
event, or the proposed grant of an attempt. -/
def Input.observed : Input → List (Tower.Event UInt64)
  | .command c _ => [c.event]
  | .attempt b _ => [.request b.visit]
  | .release _ _ => []

/-- A grant or a release of the ledger. -/
def ledgerEvent : Tower.Event UInt64 → Bool
  | .grant _ | .release _ => true
  | _ => false

/-- The record keeps everything observed, refusals included: apart from grants and releases, it
is the commands' events and the proposed grants of the attempts, in input order. -/
theorem observed_kept (inputs : List Input) :
    (record inputs).filter (fun e => !ledgerEvent e) = inputs.flatMap Input.observed := by
  induction inputs using Issued.concat_induction with
  | nil => simp [record, console]
  | concat inputs i ih =>
    rw [record_step, List.filter_append, ih, List.flatMap_append]
    congr 1
    cases i with
    | command c o =>
      have := ordinary_event o
      cases c <;> simp_all [Input.expected, Input.observed, ledgerEvent, Command.event]
    | attempt b pass =>
      simp only [Input.expected, Input.observed, List.map_cons, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      split <;> simp [ledgerEvent, Command.event]
    | release b pass =>
      simp only [Input.expected, Input.observed, List.flatMap_cons, List.flatMap_nil]
      split <;> simp [ledgerEvent, Command.event]

/-! The calls of the module. -/

/-- The calls whose words decide an input on the host's words `H` after the history `h`, and
the meaning of those words.  For an attempt they are the survey fold over the stored slots and
the `reply` call, whose last word is the console's granted word, 1 exactly when the proposed
grant passes.  For a release attempt it is the `survey` call on the movement's own slot, whose
fourth word is the console's occupied word, 1 exactly when the movement has an open duty.  The
release also reads the stored recovered word, which no call returns, 1 exactly when the
authority is recovered.  An ordinary command adds no call beyond its own. -/
def InputCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (H : Host)
    (h : List (Tower.Event UInt64)) : Input → Prop
  | .command _ _ => True
  | .attempt b _ =>
    Surveys mod env store H b (0, 0, 0) H.keys (H.surveyFold b) ∧
    (∀ i, Returned mod env store 26
      [i, H.mode, H.recovered, (H.surveyFold b).1, (H.surveyFold b).2.1, (H.surveyFold b).2.2]
      [i, 0, (H.answer b).status, (H.answer b).free, (H.answer b).unheld, grantedWord H b]) ∧
    grantedWord H b = bit (decide (Grant h b.visit))
  | .release b _ =>
    (∀ i, Returned mod env store 25
      ([i, 0, 0, 0] ++ (H.slots b).list ++ [b.airport, b.strip, b.airport, b.strip])
      [i, 0, (own H b).disputed, dutyWord H b, (own H b).held]) ∧
    dutyWord H b = bit (decide (Obligated h b.visit)) ∧
    H.recovered = bit (decide (Recovered h))

/-- The calls of the console for a list of inputs from empty words: the calls of every command
that it sends, which `Demos.ATC.Tower.Calls` states with the specification's answers, and for
every input the calls whose words decide it, on the words and the record after the inputs before
it. -/
def ConsoleCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (inputs : List Input) : Prop :=
  Calls mod env store Host.empty [] (console inputs).2 ∧
  ∀ pre i post, inputs = pre ++ i :: post →
    InputCalls mod env store (console pre).1 (record pre) i

theorem survey_id (id d o g : UInt64) (w : SlotWords) (a s a' s' : UInt64) :
    survey id d o g w a s a' s' = { survey 0 d o g w a s a' s' with id := id } := by
  unfold survey
  split <;> rfl

theorem input_calls (env : HostEnv Unit) (store : Store Unit) {H : Host}
    {h : List (Tower.Event UInt64)} (rep : H.Represents h) (i : Input) :
    InputCalls compiled.module env store H h i := by
  cases i with
  | command c o => trivial
  | attempt b pass =>
    refine ⟨surveys env store rep b, fun i => ?_, granted_spec rep b⟩
    have call := call_reply env store i H.mode H.recovered (H.surveyFold b).1
      (H.surveyFold b).2.1 (H.surveyFold b).2.2
    rw [reply_id] at call
    have code : (H.answer b).code = 0 := by rw [answer_spec rep b]
    simp only [Host.answer] at code
    simp only [ReplyWords.list, code] at call
    exact call
  | release b pass =>
    refine ⟨fun i => ?_, duty_spec rep b, recovered_spec rep⟩
    have call := call_survey env store i 0 0 0 (H.slots b) b.airport b.strip b.airport b.strip
    rw [survey_id] at call
    have code : (own H b).code = 0 := by
      have e := survey_step 0 false false false (rep.valid b) b b
      have zero : bit false = 0 := rfl
      rw [zero] at e
      unfold own
      rw [e]
    simp only [own] at code
    simp only [SurveyReply.list, code] at call
    exact call

/-- The console's calls of the compiled tower module meet `ConsoleCalls` for every input list
from empty words. -/
theorem console_calls (env : HostEnv Unit) (store : Store Unit) (inputs : List Input) :
    ConsoleCalls compiled.module env store inputs :=
  ⟨series env store _, fun pre i _ _ => input_calls env store (represents pre) i⟩

end Demos.ATC.Reserve
