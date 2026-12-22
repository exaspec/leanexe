module

public import LeanExe.Base

@[expose] public section

/-! A shared ledger of runway grants and visit duties, stated over histories.  This is the
project's policy for research.  It does not prescribe FAA procedure.

The project allows at most one active movement on each physical runway.  A runway key `ρ` names
one airport and one physical runway, and every position and both reciprocal designators of that
runway resolve to the same key.  A visit key `κ` names one movement: an arrival, a departure, a
vehicle operation, a crossing, or a tug.  The setup binds each visit key to its runway key and kind
once (`bind`), and the binding never changes.  A later visit, even by the same aircraft or
vehicle, gets a new visit key.  A group counts as one visit only when the host establishes that its
members are the same addressed visit and resolves each member through the convoy monitor, and the
group's grant and release requirements then include that resolution of every member.

The history lists the ledger's inputs oldest first, interleaved across runways, visits, and
positions.  An observation records a fact about one visit, a notice records a closure, a reopening,
or a change of shift on one runway, a proposal asks for a grant for one visit, and a reconciliation
asks to close the open items of one visit.  Each input is recorded with the decision that `Allows`
gives on the records before it (`labels`).  The rules:

* An observed issued instruction, entry, or occupancy opens the outstanding duty of its own visit,
  whether or not a grant was sought or refused (`Open`).  Every observation is recorded, and no
  observation creates, renews, or ends a grant.  A later opening observation renews the duty.
* A proposal is granted exactly when the visit is fresh (`Used` fails: it never held a grant and no
  opening was observed for it), the caller states its roster complete, the checks are endorsed
  (`Endorsed`: a nonempty list whose every result is met), no visit holds a grant on the runway
  (`Active`), and no listed visit of the runway has an open duty (`RosterClear`).  A refused
  proposal changes nothing.
* A reconciliation is accepted exactly when its visit holds a grant or has an open duty
  (`Outstanding`) and its checks are endorsed.  It ends that visit's grant and duty and leaves
  every other visit and runway unchanged.  A reconciliation with no open item of its visit has no
  effect.

The external monitors are separate from these rules.  Each monitor reads the facts of its own visit,
of a group's members, or of its runway, such as a closure, and reports one result: met, failed,
pending, unknown, or inconsistent.  For each proposal and reconciliation the host evaluates every
requirement that applies to the action at that point of the history and passes the results as
`checks`, so the results describe the facts up to the action.  An omitted requirement makes the list
incomplete, which the rules cannot detect, and an empty list is unknown.  The release requirements
establish the visit's completion after its latest opening: physical clearance or a valid
stopped-short cancellation path, matched reports, and the resolution of each group member when the
visit is a group.

The host establishes the following.  Each visit key has one binding for all time and is never
reused.  The history starts with the ledger, holds every opening observation of every visit in the
order in which the host receives them, and is kept for the ledger's whole life: the owner of every
runway and the flags of every visit last as long as the ledger, and a discarded flag would make a
used visit fresh.  The evidence for a visit is fresh and current, and nothing is inferred from
silence, a transmission, an emergency, or a handoff between positions.  A late opening observation
of a reconciled visit opens its duty again and blocks new grants on its runway until a new
reconciliation, so the host passes the first report of every observation, also one that arrives
after a reconciliation, and no stale copy of one that it already passed.  The roster of a proposal
that the caller states complete lists every visit of the proposal's runway with an open duty
(`Covers`); listing every visit of the runway that has an input meets this (`covers_seen`).  The
rules hold for any interleaving of these inputs. -/

namespace Demos.ATC.Ledger

/-- The result of an external monitor: 1 met, 2 failed, 3 pending, 4 unknown, 5 inconsistent. -/
inductive Result where
  | met | failed | pending | unknown | inconsistent
  deriving DecidableEq, Repr

inductive Kind where
  | arrival | departure | vehicle | crossing | tug
  deriving DecidableEq, Repr

/-- The immutable binding of a visit key. -/
structure Visit (ρ : Type) where
  runway : ρ
  kind : Kind
  deriving DecidableEq, Repr

/-- Observed facts about one visit.  An issued instruction, an observed entry, and an observed
occupancy open the visit's duty.  The others are evidence for the monitors. -/
inductive Observation where
  | issued | entered | occupied
  | clear | stopShort | cancel | report | transmission | emergency | handoff
  deriving DecidableEq, Repr

def Observation.opens : Observation → Bool
  | .issued | .entered | .occupied => true
  | _ => false

/-- Facts about a runway as a whole. -/
inductive Notice where
  | closure | reopening | shift
  deriving DecidableEq, Repr

inductive Input (ρ κ : Type) where
  | observe (k : κ) (o : Observation)
  | propose (k : κ) (roster : List κ) (complete : Bool) (checks : List Result)
  | reconcile (k : κ) (checks : List Result)
  | notice (r : ρ) (n : Notice)
  deriving DecidableEq, Repr

inductive Reply where
  | recorded | granted | reconciled
  | reused | incomplete | unendorsed (worst : Result) | held | outstanding
  | unmatched
  deriving DecidableEq, Repr

/-- An input of the history with the ledger's decision on it. -/
structure Record (ρ κ : Type) where
  input : Input ρ κ
  accepted : Bool
  deriving DecidableEq, Repr

variable {ρ κ : Type}

def Input.subject : Input ρ κ → Option κ
  | .observe k _ | .propose k .. | .reconcile k _ => some k
  | .notice .. => none

def Input.Opens (k : κ) : Input ρ κ → Prop
  | .observe j o => j = k ∧ o.opens = true
  | _ => False

def Input.Proposes (k : κ) : Input ρ κ → Prop
  | .propose j .. => j = k
  | _ => False

def Input.Reconciles (k : κ) : Input ρ κ → Prop
  | .reconcile j _ => j = k
  | _ => False

/-! ## Results -/

/-- The checks endorse an action: there is at least one, and every one is met.  An empty list is
unknown.  A list that omits an applicable requirement cannot be told from a complete one, so the
host supplies every requirement that applies. -/
def Endorsed (cs : List Result) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, c = .met

def Result.rank : Result → Nat
  | .met => 0 | .pending => 1 | .unknown => 2 | .failed => 3 | .inconsistent => 4

/-- The worse of two results, in the order met, pending, unknown, failed, inconsistent. -/
def worse (a b : Result) : Result := if a.rank < b.rank then b else a

def gather (acc : Option Result) (c : Result) : Option Result :=
  some (match acc with
    | none => c
    | some a => worse a c)

/-- The worst result of the checks, unknown when there are none.  It names the reason of a
refusal. -/
def summary (cs : List Result) : Result := (cs.foldl gather none).getD .unknown

/-! ## Conditions over the records -/

/-- Some element that `start` accepts has no later element that `stop` accepts. -/
def Live {α : Type} (start stop : α → Prop) (l : List α) : Prop :=
  ∃ u x w, l = u ++ x :: w ∧ start x ∧ ∀ y ∈ w, ¬ stop y

/-- An accepted proposal for `k`. -/
def Granted (k : κ) (y : Record ρ κ) : Prop := y.accepted = true ∧ y.input.Proposes k

/-- An accepted reconciliation for `k`. -/
def Released (k : κ) (y : Record ρ κ) : Prop := y.accepted = true ∧ y.input.Reconciles k

/-- An opening observation of `k`, whatever the ledger decided before it. -/
def Opening (k : κ) (y : Record ρ κ) : Prop := y.input.Opens k

/-- `k` holds a grant: an accepted proposal with no later accepted reconciliation. -/
def Holds (L : List (Record ρ κ)) (k : κ) : Prop := Live (Granted k) (Released k) L

/-- `k` has an open duty: an opening observation with no later accepted reconciliation. -/
def Open (L : List (Record ρ κ)) (k : κ) : Prop := Live (Opening k) (Released k) L

def Outstanding (L : List (Record ρ κ)) (k : κ) : Prop := Holds L k ∨ Open L k

/-- `k` held a grant or had an opening observed, and so can never be granted. -/
def Used (L : List (Record ρ κ)) (k : κ) : Prop := ∃ y ∈ L, Granted k y ∨ Opening k y

/-- Some visit of runway `r` holds a grant. -/
def Active (bind : κ → Visit ρ) (L : List (Record ρ κ)) (r : ρ) : Prop :=
  ∃ k, (bind k).runway = r ∧ Holds L k

/-- No listed visit of runway `r` has an open duty. -/
def RosterClear (bind : κ → Visit ρ) (L : List (Record ρ κ)) (r : ρ) (roster : List κ) : Prop :=
  ∀ j ∈ roster, (bind j).runway = r → ¬ Open L j

/-- The roster lists every visit of runway `r` with an open duty. -/
def Covers (bind : κ → Visit ρ) (L : List (Record ρ κ)) (r : ρ) (roster : List κ) : Prop :=
  ∀ j, (bind j).runway = r → Open L j → j ∈ roster

/-- The decision on an input after the records `L`. -/
def Allows (bind : κ → Visit ρ) (L : List (Record ρ κ)) : Input ρ κ → Prop
  | .observe .. | .notice .. => True
  | .propose k roster complete cs =>
    ¬ Used L k ∧ complete = true ∧ Endorsed cs ∧ ¬ Active bind L (bind k).runway ∧
      RosterClear bind L (bind k).runway roster
  | .reconcile k cs => Outstanding L k ∧ Endorsed cs

/-! ## Decision procedures

The instances decide the conditions through every position of the records, independently of the
ledger's machine, so that the kernel can evaluate them on test histories. -/

/-- The condition of `Live` at the first element of a suffix. -/
def LiveFrom {α : Type} (start stop : α → Prop) : List α → Prop
  | [] => False
  | x :: w => start x ∧ ∀ y ∈ w, ¬ stop y

theorem live_iff_drop {α : Type} {start stop : α → Prop} {l : List α} :
    Live start stop l ↔ ∃ i ∈ List.range l.length, LiveFrom start stop (l.drop i) := by
  constructor
  · rintro ⟨u, x, w, rfl, st, sp⟩
    refine ⟨u.length, List.mem_range.mpr (by simp), ?_⟩
    simpa [LiveFrom] using ⟨st, sp⟩
  · rintro ⟨i, mem, live⟩
    have lt := List.mem_range.mp mem
    cases eq : l.drop i with
    | nil => simp [List.drop_eq_nil_iff] at eq; omega
    | cons x w =>
      rw [eq] at live
      exact ⟨l.take i, x, w, by rw [← eq, List.take_append_drop], live⟩

instance {α : Type} (start stop : α → Prop) [DecidablePred start] [DecidablePred stop] :
    (l : List α) → Decidable (LiveFrom start stop l)
  | [] => isFalse id
  | x :: w => inferInstanceAs (Decidable (start x ∧ ∀ y ∈ w, ¬ stop y))

instance {α : Type} (start stop : α → Prop) [DecidablePred start] [DecidablePred stop]
    (l : List α) : Decidable (Live start stop l) :=
  decidable_of_iff _ live_iff_drop.symm

variable [DecidableEq ρ] [DecidableEq κ]

instance (k : κ) : (x : Input ρ κ) → Decidable (x.Opens k)
  | .observe j o => inferInstanceAs (Decidable (j = k ∧ o.opens = true))
  | .propose .. | .reconcile .. | .notice .. => isFalse id

instance (k : κ) : (x : Input ρ κ) → Decidable (x.Proposes k)
  | .propose j .. => inferInstanceAs (Decidable (j = k))
  | .observe .. | .reconcile .. | .notice .. => isFalse id

instance (k : κ) : (x : Input ρ κ) → Decidable (x.Reconciles k)
  | .reconcile j _ => inferInstanceAs (Decidable (j = k))
  | .observe .. | .propose .. | .notice .. => isFalse id

instance (k : κ) (y : Record ρ κ) : Decidable (Granted k y) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (k : κ) (y : Record ρ κ) : Decidable (Released k y) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (k : κ) (y : Record ρ κ) : Decidable (Opening k y) :=
  inferInstanceAs (Decidable (y.input.Opens k))

instance (L : List (Record ρ κ)) (k : κ) : Decidable (Holds L k) :=
  inferInstanceAs (Decidable (Live _ _ _))

instance (L : List (Record ρ κ)) (k : κ) : Decidable (Open L k) :=
  inferInstanceAs (Decidable (Live _ _ _))

instance (L : List (Record ρ κ)) (k : κ) : Decidable (Outstanding L k) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (L : List (Record ρ κ)) (k : κ) : Decidable (Used L k) :=
  inferInstanceAs (Decidable (∃ y ∈ L, _))

instance (cs : List Result) : Decidable (Endorsed cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (bind : κ → Visit ρ) (L : List (Record ρ κ)) (r : ρ) (roster : List κ) :
    Decidable (RosterClear bind L r roster) :=
  inferInstanceAs (Decidable (∀ j ∈ roster, _))

/-- The visit of a record, if it is of runway `r` and holds a grant. -/
def HeldOn (bind : κ → Visit ρ) (L : List (Record ρ κ)) (r : ρ) (y : Record ρ κ) : Prop :=
  match y.input.subject with
  | some k => (bind k).runway = r ∧ Holds L k
  | none => False

instance (bind : κ → Visit ρ) (L : List (Record ρ κ)) (r : ρ) (y : Record ρ κ) :
    Decidable (HeldOn bind L r y) := by
  unfold HeldOn
  split
  · exact inferInstanceAs (Decidable (_ ∧ _))
  · exact isFalse id

theorem live_mem {α : Type} {start stop : α → Prop} {l : List α} (h : Live start stop l) :
    ∃ x ∈ l, start x := by
  obtain ⟨u, x, w, rfl, st, -⟩ := h
  exact ⟨x, by simp, st⟩

omit [DecidableEq ρ] [DecidableEq κ] in
theorem active_iff {bind : κ → Visit ρ} {L : List (Record ρ κ)} {r : ρ} :
    Active bind L r ↔ ∃ y ∈ L, HeldOn bind L r y := by
  constructor
  · rintro ⟨k, rk, hk⟩
    obtain ⟨y, mem, -, prop⟩ := live_mem hk
    refine ⟨y, mem, ?_⟩
    unfold HeldOn
    revert prop
    generalize y.input = x
    cases x with
    | propose j roster complete cs =>
      rintro rfl
      exact ⟨rk, hk⟩
    | observe j o => exact False.elim
    | reconcile j cs => exact False.elim
    | notice r' n => exact False.elim
  · rintro ⟨y, -, held⟩
    unfold HeldOn at held
    split at held
    · exact ⟨_, held⟩
    · exact held.elim

instance (bind : κ → Visit ρ) (L : List (Record ρ κ)) (r : ρ) : Decidable (Active bind L r) :=
  decidable_of_iff _ active_iff.symm

instance (bind : κ → Visit ρ) (L : List (Record ρ κ)) :
    (x : Input ρ κ) → Decidable (Allows bind L x)
  | .observe .. | .notice .. => isTrue trivial
  | .propose k roster complete cs =>
    inferInstanceAs (Decidable (¬ Used L k ∧ complete = true ∧ Endorsed cs ∧
      ¬ Active bind L (bind k).runway ∧ RosterClear bind L (bind k).runway roster))
  | .reconcile k cs => inferInstanceAs (Decidable (Outstanding L k ∧ Endorsed cs))

/-! ## The labelled history and the specified reply -/

/-- The records of a history: each input with the decision on the records before it. -/
def labels (bind : κ → Visit ρ) (h : List (Input ρ κ)) : List (Record ρ κ) :=
  h.foldl (fun L x => L ++ [⟨x, decide (Allows bind L x)⟩]) []

/-- The reply to an input after the records `L`, with the reason of a refusal in a fixed order:
a used visit, an incomplete roster, unendorsed checks, a grant on the runway, and an open duty of a
listed visit of the runway; for a reconciliation, no open item of its visit and unendorsed
checks. -/
def specReply (bind : κ → Visit ρ) (L : List (Record ρ κ)) : Input ρ κ → Reply
  | .observe .. | .notice .. => .recorded
  | .propose k roster complete cs =>
    if Used L k then .reused
    else if complete = false then .incomplete
    else if ¬ Endorsed cs then .unendorsed (summary cs)
    else if Active bind L (bind k).runway then .held
    else if ¬ RosterClear bind L (bind k).runway roster then .outstanding
    else .granted
  | .reconcile k cs =>
    if ¬ Outstanding L k then .unmatched
    else if ¬ Endorsed cs then .unendorsed (summary cs)
    else .reconciled

/-- The specified replies to every input of a history, in order. -/
def specReplies (bind : κ → Visit ρ) (h : List (Input ρ κ)) : List Reply :=
  (h.foldl (fun (acc : List (Record ρ κ) × List Reply) x =>
    (acc.1 ++ [⟨x, decide (Allows bind acc.1 x)⟩], acc.2 ++ [specReply bind acc.1 x])) ([], [])).2

end Demos.ATC.Ledger
