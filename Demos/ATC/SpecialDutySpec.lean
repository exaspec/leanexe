module

public import LeanExe.Base

@[expose] public section

/-! Three duties of controllers at a helicopter or powered-lift movement and on a controlled sea
lane, from FAA Order JO 7110.65BB Change 3.  Each check concerns its duty alone: it decides no
clearance, and it is separate from the checks of taxi mode, movement area, authorizations, wind,
proximity, pad separation, and sea-lane spacing.

## Facts and answers

A host supplies each fact as unknown, yes, no, or conflict (contradictory evidence).  A fact
admits the truth values that it allows: unknown both, yes true, no false, and conflict none.  A
case is one truth value for each fact, and the case is admitted when every fact that the check
reads admits its value.  `Answer` is inconsistent when no case is admitted, the common outcome when
every admitted case has the same one, and unknown when two admitted cases differ.  A conflict in
any fact that a check reads therefore gives inconsistent, also when another fact makes the duty
inapplicable.

## Supplementary instructions and cautions, 3-11-1(a–c)

The host selects one duty for one directive of a helicopter or powered-lift taxi: supplementary
ground instructions (the surface taxi phraseology, also for hover and air taxi as appropriate),
an avoidance instruction, an altitude limit, a caution, an instruction to land and contact the
tower, or an instruction to hold for a stated reason.  The host selects the one terminal option
that applies, if any, so neither terminal instruction applies by default.  The facts are:
(a) whether the duty applies to this movement; (b) whether the observed content concerns the
right aircraft, visit, and instruction, and for a composite duty whether both parts belong to
that one directive; (c) whether the first and (d) the second item were observed during the
opportunity; (e) whether the communication opportunity closed; and (f) whether the record is
complete.  The second item is contact for land and contact and the reason for a hold.  One-part
duties do not read it, so a conflict there counts for nothing.  In a case, an inapplicable duty
is outside scope, a supplied duty met, an unsupplied duty on an open opportunity pending, and at
closure failed for a complete record and unknown for an incomplete one.

## The preference for a clearance, 3-11-2(a) and 3-11-6(a)

For one decision at the relevant place and time, the facts state the applicable context, whether
the choice concerns extended hover or air taxi, whether the takeoff or landing clearance is
feasible with the required separation and every other prerequisite, and whether that clearance
was issued in lieu of the extended taxi.  In a case the preference applies only when the first
three hold, and then it is met when the clearance was issued and failed otherwise.  Otherwise
the case is outside scope.  The choice is the comparison point, so no answer is pending, and no
duration defines extended taxi.  An unknown feasibility admits a case outside scope, so it never
yields failed.

## Follow-up after line up and wait on a sea lane, the note after 3-12-2(b)

The note recommends a takeoff or other clearance as soon as practical after a line-up-and-wait
clearance.  It is guidance, and the check claims nothing about a lawful or safe clearance.  A
`Luaw` designates one such instruction by its floatplane, visit, controlled lane, and instruction
words.  The record starts immediately after that instruction, whose applicability the caller has
established, and lists observations in the order they occurred: a takeoff clearance, another
clearance, a reminder, another message or instruction, or the closure of the first practical
opportunity for a follow-up, which the caller marks.  Each observation carries plane, visit,
lane, and instruction words, and an observation matches when its four words are the designated
ones.  The follow-up is met when a matching takeoff or other clearance comes
before every matching closure.  Without one, it is pending while no matching closure is in the
record, and after one it is failed for a complete record and unknown for an incomplete one.

## Host assumptions

The host supplies accurate identities, the true order of the record, and truthful facts and
observations.  An item counts as observed only when it was delivered during the opportunity, and
the record is complete only when it holds every relevant communication of the opportunity.  For
the follow-up, an observation carries the four designated words exactly when it belongs to the
follow-up of the designated line-up instruction, the record holds every matching closure from
that instruction on, and a complete record also holds every matching clearance before the first
matching closure. -/

namespace Demos.ATC.SpecialDuty

/-- A supplied fact, words 0 to 3. -/
inductive Fact where
  | unknown | yes | no | conflict
  deriving DecidableEq, Repr

/-- The truth values that a fact admits. -/
def Fact.Admits : Fact → Bool → Prop
  | .unknown, _ => True
  | .yes, b => b = true
  | .no, b => b = false
  | .conflict, _ => False

/-- Outcome codes 0 to 6. -/
inductive Code where
  | invalid | met | failed | pending | unknown | inconsistent | outside
  deriving DecidableEq, Repr

/-- The answer over admitted cases: inconsistent without one, the common outcome when all agree,
and unknown when two differ. -/
def Answer {W : Type} (Admits : W → Prop) (outcome : W → Code) (c : Code) : Prop :=
  (¬ (∃ w, Admits w) ∧ c = .inconsistent) ∨
  ((∃ w, Admits w) ∧ ∀ w, Admits w → outcome w = c) ∨
  (c = .unknown ∧ ∃ w w', Admits w ∧ Admits w' ∧ outcome w ≠ outcome w')

/-! Supplementary instructions and cautions. -/

/-- The duty selected for one directive, tags 1 to 6. -/
inductive Duty where
  | ground | avoid | altitude | caution | landContact | holdReason
  deriving DecidableEq, Repr

/-- Land and contact, and hold for a reason, have two parts. -/
def Duty.composite : Duty → Bool
  | .ground | .avoid | .altitude | .caution => false
  | .landContact | .holdReason => true

/-- The facts of a duty with `Fact`, and a case with `Bool`. -/
structure Delivery (α : Type) where
  applicable : α
  addressed : α
  first : α
  second : α
  closed : α
  complete : α
  deriving DecidableEq, Repr

def Delivery.Admits (d : Duty) (f : Delivery Fact) (w : Delivery Bool) : Prop :=
  f.applicable.Admits w.applicable ∧ f.addressed.Admits w.addressed ∧ f.first.Admits w.first ∧
    (d.composite = true → f.second.Admits w.second) ∧ f.closed.Admits w.closed ∧
    f.complete.Admits w.complete

def Delivery.outcome (d : Duty) (w : Delivery Bool) : Code :=
  if !w.applicable then .outside
  else if w.addressed && w.first && (!d.composite || w.second) then .met
  else if !w.closed then .pending
  else if w.complete then .failed
  else .unknown

/-! The preference for a clearance. -/

/-- The facts of a decision with `Fact`, and a case with `Bool`. -/
structure Choice (α : Type) where
  context : α
  extended : α
  feasible : α
  issued : α
  deriving DecidableEq, Repr

def Choice.Admits (f : Choice Fact) (w : Choice Bool) : Prop :=
  f.context.Admits w.context ∧ f.extended.Admits w.extended ∧ f.feasible.Admits w.feasible ∧
    f.issued.Admits w.issued

def Choice.outcome (w : Choice Bool) : Code :=
  if w.context && w.extended && w.feasible then (if w.issued then .met else .failed)
  else .outside

/-! Follow-up after line up and wait. -/

/-- The designated line-up-and-wait instruction. -/
structure Luaw where
  plane : UInt64
  visit : UInt64
  lane : UInt64
  instruction : UInt64
  deriving DecidableEq, Repr

/-- The kind of an observation, tags 1 to 5. -/
inductive Act where
  | takeoff | clearance | reminder | message | closure
  deriving DecidableEq, Repr

/-- An observation and its plane, visit, lane, and instruction words. -/
structure Note where
  act : Act
  about : Luaw
  deriving DecidableEq, Repr

def Note.Clears (d : Luaw) (n : Note) : Prop :=
  n.about = d ∧ (n.act = .takeoff ∨ n.act = .clearance)

def Note.Closes (d : Luaw) (n : Note) : Prop := n.about = d ∧ n.act = .closure

instance (d : Luaw) (n : Note) : Decidable (n.Clears d) := by
  unfold Note.Clears
  infer_instance

instance (d : Luaw) (n : Note) : Decidable (n.Closes d) := by
  unfold Note.Closes
  infer_instance

/-- A matching clearance comes before every matching closure. -/
def Followed (d : Luaw) (l : List Note) : Prop :=
  ∃ pre n post, l = pre ++ n :: post ∧ n.Clears d ∧ ∀ x ∈ pre, ¬ x.Closes d

/-- The finding of the follow-up for a record and the supplied completeness. -/
def Finding (d : Luaw) (l : List Note) (complete : Bool) : Code → Prop
  | .met => Followed d l
  | .pending => ¬ Followed d l ∧ ∀ x ∈ l, ¬ x.Closes d
  | .failed => ¬ Followed d l ∧ (∃ x ∈ l, x.Closes d) ∧ complete = true
  | .unknown => ¬ Followed d l ∧ (∃ x ∈ l, x.Closes d) ∧ complete = false
  | _ => False

end Demos.ATC.SpecialDuty
