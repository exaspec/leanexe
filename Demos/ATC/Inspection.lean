module

public import Demos.ATC.InspectionSpec

@[expose] public section

/-! The executable checker.  The host keeps the evidence of each key of its inventory, starting
from `blank`, and applies `advance` to it for each event in the order in which the events
happened.  `advance` matches the event's key against the evidence's own key, and a raise of a
condition against the report key of a dissemination or a notification; every other event leaves
the evidence unchanged.  The criteria `grade` and `fits` of `Demos/ATC/InspectionSpec.lean` then
read the evidence directly. -/

namespace Demos.ATC.Inspection

inductive Tag where
  | raise
  | discharge
  | lapse
  | judge
  deriving DecidableEq, Repr, Inhabited

/-- An event as a record: the point and the value matter only for a judgment. -/
structure Act where
  tag : Tag
  key : Key
  point : Point
  value : Bool
  deriving DecidableEq, Repr, Inhabited

def Event.act : Event → Act
  | .raise k => ⟨.raise, k, .requires, false⟩
  | .discharge k => ⟨.discharge, k, .requires, false⟩
  | .lapse k => ⟨.lapse, k, .requires, false⟩
  | .judge k p b => ⟨.judge, k, p, b⟩

def Event.key : Event → Key
  | .raise k | .discharge k | .lapse k | .judge k _ _ => k

/-- Equality of keys, field by field. -/
def Key.same (k l : Key) : Bool := k.kind == l.kind && k.id == l.id && k.other == l.other

/-- The values after one more judgment `b` on the point `p`. -/
def Values.put (s : Values) (p : Point) (b : Bool) : Values :=
  match p with
  | .requires => { s with requires := s.requires.note b }
  | .present => { s with present := s.present.note b }
  | .content => { s with content := s.content.note b }
  | .retention => { s with retention := s.retention.note b }
  | .dated => { s with dated := s.dated.note b }
  | .familiarity => { s with familiarity := s.familiarity.note b }
  | .emergency => { s with emergency := s.emergency.note b }
  | .notam => { s with notam := s.notam.note b }
  | .pedestrians => { s with pedestrians := s.pedestrians.note b }
  | .discrepancy => { s with discrepancy := s.discrepancy.note b }
  | .qualified => { s with qualified := s.qualified.note b }
  | .category => { s with category := s.category.note b }
  | .safety => { s with safety := s.safety.note b }
  | .recipient => { s with recipient := s.recipient.note b }
  | .channel => { s with channel := s.channel.note b }
  | .removal => { s with removal := s.removal.note b }
  | .placement => { s with placement := s.placement.note b }
  | .materials => { s with materials := s.materials.note b }
  | .commencement => { s with commencement := s.commencement.note b }
  | .available => { s with available := s.available.note b }
  | .insufficient => { s with insufficient := s.insufficient.note b }

def Values.blank : Values :=
  ⟨.unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown,
    .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown,
    .unknown, .unknown, .unknown⟩

/-- The evidence of `k` before any event. -/
def blank (k : Key) : Evidence := ⟨k, Values.blank, false, false, false, false, false⟩

/-- A raise of `r` triggers `k`: for a dissemination or a notification `r` is its report key, a
standing key has no trigger, and for every other key `r` is `k`. -/
def opens (k r : Key) : Bool :=
  if k.kind.relayed then k.answers r else if k.kind.standing then false else r.same k

/-- The evidence after the event `x`: the evidence of an irregular key does not change; a first
trigger makes the key due, and a second trigger, or a raise of a dissemination, notification, or
standing key itself, makes it irregular and changes nothing else; a discharge sets `acted` after
a trigger, and a lapse sets `missed` while it is due, and either ends the due duty; a judgment on
an action counts after a discharge, and any other judgment on a standing key or after a trigger.
Every other event changes nothing. -/
def advance (e : Evidence) (x : Act) : Evidence :=
  if e.irregular then e
  else if x.tag == .raise then
    if opens e.key x.key then
      if e.raised then { e with irregular := true } else { e with raised := true, due := true }
    else if (e.key.kind.relayed || e.key.kind.standing) && x.key.same e.key then
      { e with irregular := true }
    else e
  else if x.key.same e.key then
    match x.tag with
    | .discharge => { e with acted := e.acted || e.raised, due := false }
    | .lapse => { e with missed := e.missed || e.due, due := false }
    | _ =>
      if (x.point.action && e.acted) || (!x.point.action && (e.key.kind.standing || e.raised))
      then { e with values := e.values.put x.point x.value }
      else e
  else e

/-- The evidence of `k` after a history, newest first. -/
def run (k : Key) : List Event → Evidence
  | [] => blank k
  | f :: h => advance (run k h) f.act

end Demos.ATC.Inspection
