module

public import Demos.ATC.TaxiRule

@[expose] public section

/-! Synthetic cases for the taxi monitor and for 3-7-2(c).  The keys are local to this fixture.
The runway 13R/31L, crossed at K and L, and the runway 4L/22R, crossed at J, carry the names of
the request; the vertices, segments, distances, and times describe no real airport.  Each case
pins the first failed check and its position. -/

namespace Demos.ATC.Taxi.Cases

open Routing

def site : Id .airport := ⟨20⟩

/-- 13R/31L: the low heading is 13R, the high heading 31L. -/
def r31 : Runway := ⟨site, ⟨1⟩⟩
/-- 4L/22R: the low heading is 4L. -/
def r4 : Runway := ⟨site, ⟨2⟩⟩

def pointK : Point := ⟨r31, ⟨11⟩⟩
def pointL : Point := ⟨r31, ⟨12⟩⟩
def pointJ : Point := ⟨r4, ⟨10⟩⟩
/-- The strip and intersection keys of K at another airport. -/
def foreignK : Point := ⟨⟨⟨21⟩, ⟨1⟩⟩, ⟨11⟩⟩

def tower : Position := ⟨1⟩
def ground : Position := ⟨2⟩

def field : Airport :=
  ⟨site, [⟨pointK, tower, ground⟩, ⟨pointJ, tower, ground⟩, ⟨pointL, tower, ground⟩]⟩

def ramp : Vertex := ⟨1⟩
def holdK : Vertex := ⟨2⟩
def farK : Vertex := ⟨3⟩
def holdJ : Vertex := ⟨4⟩
def farJ : Vertex := ⟨5⟩
def gate : Vertex := ⟨6⟩
def apron : Vertex := ⟨7⟩

/-- From the ramp a taxiway leads to the hold at K and another to the hold at J.  The segment
from the hold at K to the far side crosses 31L at K, and a plain segment joins the same
vertices.  The far side of K is a hold for 31L as well, from which a segment crosses back at K. -/
def graph : Graph where
  airport := site
  segments := [⟨ramp, holdK, none⟩, ⟨ramp, holdJ, none⟩, ⟨holdK, farK, some pointK⟩,
    ⟨holdK, farK, none⟩, ⟨farK, holdK, some pointK⟩, ⟨farK, holdJ, none⟩,
    ⟨holdJ, farJ, some pointJ⟩, ⟨farJ, gate, none⟩, ⟨farK, apron, none⟩]
  holds := [(holdK, r31), (farK, r31), (holdJ, r4)]

def aircraft : Aircraft := ⟨29⟩
def other : Aircraft := ⟨30⟩

def config : Config := ⟨field, graph, aircraft, ramp⟩

/-- 31L names the high heading of 13R/31L, and 4L the low heading of 4L/22R. -/
def crossK : RunwayCrossing := ⟨.high, ⟨pointK, tower, ground⟩⟩
def crossJ : RunwayCrossing := ⟨.low, ⟨pointJ, tower, ground⟩⟩

/-- Across 31L at K, then across 4L at J, to the gate. -/
def route : List Step :=
  [.taxi holdK, .cross farK crossK, .taxi holdJ, .cross farJ crossJ, .taxi gate]

def issue (number : Nat) (start : Vertex) (steps : List Step) (goal : Vertex) (time : Nat) :
    Record :=
  .revised ⟨aircraft, number, start, steps, goal, true, time⟩

def eye : Source := ⟨1⟩

def seen (a b : Vertex) (label : Option Point) (grant : Grant) (time : Nat) : Record :=
  .moved ⟨aircraft, ⟨a, b, label⟩, false, grant, eye, time⟩

def visit (revision ordinal : Nat) : Key := ⟨aircraft, revision, ordinal⟩

def grantK (revision ordinal : Nat) : Grant := .crossing (visit revision ordinal) pointK

def report (revision ordinal time : Nat) : Record := .reported (visit revision ordinal) time

/-! ## A complete trip -/

def trip : List Record :=
  [issue 1 ramp route gate 0, seen ramp holdK none .vacant 10,
    seen holdK farK pointK (grantK 1 0) 20,
    report 1 0 25, seen farK holdJ none .vacant 30,
    seen holdJ farJ pointJ (.crossing (visit 1 1) pointJ) 40, report 1 1 45,
    seen farJ gate none .vacant 50]

theorem trip_complete : (run config trip).complete = true ∧ (run config trip).due = none := by
  decide +kernel

/-- The completed trip is the validated route: the sightings after the revision are the route's
segments in order, under the grants of its two crossing visits, and form a walk of the graph
from the ramp to the gate. -/
theorem trip_route :
    ∃ reqs, Route field graph ramp route gate reqs ∧
      edges trip.tail = segments ramp route ∧
      crossingGrants trip.tail = [grantK 1 0, .crossing (visit 1 1) pointJ] ∧
      Walk graph ramp (edges trip) gate := by
  obtain ⟨pre, r, post, reqs, hrs, -, -, -, -, hroute, hedges, hgrants, -, hwalk⟩ :=
    complete_trip trip_complete.1
  have hpre : pre = [] ∧ r = ⟨aircraft, 1, ramp, route, gate, true, 0⟩ ∧ post = trip.tail := by
    cases pre with
    | nil =>
      simp only [List.nil_append, trip, issue, List.cons.injEq, Record.revised.injEq] at hrs
      exact ⟨rfl, hrs.1.symm, hrs.2.symm⟩
    | cons x pre =>
      have := congrArg List.length hrs
      have h₂ := congrArg (·.head?) hrs
      simp only [trip, issue, List.head?_cons, List.cons_append, Option.some.injEq] at h₂
      subst h₂
      have := congrArg List.tail hrs
      simp only [trip, List.tail_cons, List.cons_append] at this
      have h₃ := congrArg (fun l => l.filter fun | .revised _ => true | _ => false) this
      simp [seen, report] at h₃
  obtain ⟨rfl, rfl, rfl⟩ := hpre
  refine ⟨reqs, hroute, hedges, ?_, hwalk⟩
  rw [hgrants]
  have hreqs : reqs = [⟨holdK, crossK⟩, ⟨holdJ, crossJ⟩] := by
    have := (validate_iff (a := field) (g := graph) (s := ramp) (t := gate) (steps := route)).mpr
      ⟨rfl, hroute⟩
    have h₂ : validate field graph ramp route gate = some [⟨holdK, crossK⟩, ⟨holdJ, crossJ⟩] := by
      decide +kernel
    rw [h₂] at this
    exact (Option.some.inj this).symm
  subst hreqs
  rfl

/-- Every authorized route that the validator accepts from the ramp, such as `route`, has a
completing stream. -/
example : (run config (.revised ⟨aircraft, 1, ramp, route, gate, true, 0⟩ ::
    trace config ⟨1, ramp, route, gate⟩ eye 0 0 ramp route)).complete = true :=
  complete_possible eye rfl (by
    refine ⟨⟨rfl, by decide⟩, rfl, rfl, ?_⟩
    exact ⟨_, ((validate_iff (a := field) (g := graph)).mp (by decide +kernel :
      validate field graph ramp route gate = some [⟨holdK, crossK⟩, ⟨holdJ, crossJ⟩])).2⟩)

/-! ## 31L at K assigned, 4L at J observed -/

/-- The aircraft turns toward J at the ramp and crosses 4L at J.  The first mismatched segment,
the taxi to the hold at J, is the deviation, although the route was valid, and the crossing at J
after it leaves the deviation in place. -/
def towardJ : List Record :=
  [issue 1 ramp route gate 0, seen ramp holdJ none .vacant 10,
    seen holdJ farJ pointJ (.crossing (visit 1 0) pointJ) 20]

theorem towardJ_deviates : (run config towardJ).status = .deviated 1 .target := by
  decide +kernel

theorem towardJ_judged : Judged config towardJ (.deviated 1 .target) :=
  (run_iff _ _ _).mp towardJ_deviates

/-- The sighting from the hold at K to the far side of K has the endpoints of the assigned
crossing.  Its label is checked after the endpoints: a plain segment, a crossing of 4L at J, a
crossing of 31L at L, and a crossing at K of a runway with the same keys at another airport each
deviate at that sighting.  A crossing label on the plain taxi segment from the ramp deviates as
well. -/
def atK (label : Option Point) (grant : Grant) : List Record :=
  [issue 1 ramp route gate 0, seen ramp holdK none .vacant 10, seen holdK farK label grant 20]

theorem labels :
    (run config (atK none .vacant)).status = .deviated 2 .label ∧
    (run config (atK pointJ (.crossing (visit 1 0) pointJ))).status = .deviated 2 .runway ∧
    (run config (atK pointL (.crossing (visit 1 0) pointL))).status = .deviated 2 .point ∧
    (run config (atK foreignK (.crossing (visit 1 0) foreignK))).status = .deviated 2 .runway ∧
    (run config (atK pointK (grantK 1 0))).status = .tracking ∧
    (run config [issue 1 ramp route gate 0, seen ramp holdK pointK (grantK 1 0) 10]).status =
      .deviated 1 .label := by
  decide +kernel

/-! ## Grants -/

/-- Only the grant of the current visit at K suffices: a departure reservation of 31L, the grant
of the same visit at L, the grant of the visit to another aircraft, the grant of the next visit,
and no grant each deviate. -/
theorem grants :
    (run config (atK pointK (.reservation ⟨r31, other, ⟨7⟩⟩))).status = .deviated 2 .grant ∧
    (run config (atK pointK (.crossing (visit 1 0) pointL))).status = .deviated 2 .grant ∧
    (run config (atK pointK (.crossing ⟨other, 1, 0⟩ pointK))).status = .deviated 2 .grant ∧
    (run config (atK pointK (grantK 1 1))).status = .deviated 2 .grant ∧
    (run config (atK pointK .vacant)).status = .deviated 2 .grant := by
  decide +kernel

/-- Across K and back across K.  The second crossing is a second visit to K. -/
def circuit : List Step := [.taxi holdK, .cross farK crossK, .cross holdK crossK]

/-- The grant of the first visit to K does not serve the second, even after its completion
report.  The second visit's own grant does. -/
def repeated (grant : Grant) : List Record :=
  [issue 1 ramp circuit holdK 0, seen ramp holdK none .vacant 10,
    seen holdK farK pointK (grantK 1 0) 20, report 1 0 25, seen farK holdK pointK grant 30]

theorem repeated_visit :
    (run config (repeated (grantK 1 0))).status = .deviated 4 .grant ∧
    (run config (repeated (grantK 1 1))).complete = true := by
  decide +kernel

/-- At the hold at K the controller issues revision 2 across K to the apron.  The grant of
revision 1's visit to K is stale. -/
def restated (grant : Grant) : List Record :=
  [issue 1 ramp route gate 0, seen ramp holdK none .vacant 10,
    issue 2 holdK [.cross farK crossK, .taxi apron] apron 15, seen holdK farK pointK grant 20]

theorem stale_revision :
    (run config (restated (grantK 1 0))).status = .deviated 3 .grant ∧
    (run config (restated (grantK 2 0))).status = .tracking ∧
    (run config (restated (grantK 2 0))).leg.number = 2 := by
  decide +kernel

/-! ## Completion reports -/

/-- The aircraft crosses 4L at J under its grant before the completion report of K. -/
def unreported : List Record :=
  [issue 1 ramp route gate 0, seen ramp holdK none .vacant 10,
    seen holdK farK pointK (grantK 1 0) 20,
    seen farK holdJ none .vacant 30, seen holdJ farJ pointJ (.crossing (visit 1 1) pointJ) 40]

theorem report_due : (run config unreported).status = .deviated 4 .reportDue := by
  decide +kernel

/-- A report of another visit leaves the report of K outstanding. -/
theorem other_report :
    (run config (unreported.take 4 ++ [report 1 1 35] ++ unreported.drop 4)).status =
      .deviated 5 .reportDue := by
  decide +kernel

/-! ## Revisions -/

/-- After crossing K, the controller routes the aircraft from the far side of K to the apron. -/
def rerouted (revision : Record) : List Record :=
  [issue 1 ramp route gate 0, seen ramp holdK none .vacant 10,
    seen holdK farK pointK (grantK 1 0) 20,
    revision, seen farK apron none .vacant 30]

/-- An authorized, newer, validated route at the present vertex starts a new expected suffix, and
the completion report of K stays outstanding across it.  An authorized newer revision from another
vertex, or along a segment outside the graph, cannot take effect, and progress becomes unknown at
the revision.  An older number and an unauthorized revision leave route 1 in force, so the taxi
to the apron is the first mismatched segment. -/
theorem revisions :
    (run config (rerouted (issue 2 farK [.taxi apron] apron 25))).complete = true ∧
    (run config (rerouted (issue 2 farK [.taxi apron] apron 25))).due = some (visit 1 0) ∧
    (run config (rerouted (issue 2 ramp [.taxi apron] apron 25))).status =
      .unknown 3 .unvalidated ∧
    (run config (rerouted (issue 2 farK [.taxi apron, .taxi gate] gate 25))).status =
      .unknown 3 .unvalidated ∧
    (run config (rerouted (issue 1 farK [.taxi apron] apron 25))).status = .deviated 4 .target ∧
    (run config (rerouted (.revised ⟨aircraft, 2, farK, [.taxi apron], apron, false, 25⟩))).status =
      .deviated 4 .target := by
  decide +kernel

/-- An unauthorized revision with a high number takes no effect: the taxi to the apron still
deviates from route 1, and at the hold at K a later authorized revision with the lower number 3
is admitted. -/
theorem unauthorized_number :
    (run config (rerouted (.revised ⟨aircraft, 5, farK, [.taxi apron], apron, false, 22⟩))).status =
      .deviated 4 .target ∧
    (run config ([issue 1 ramp route gate 0, seen ramp holdK none .vacant 10,
      .revised ⟨aircraft, 5, holdK, [], holdK, false, 12⟩, issue 3 holdK [] holdK 14])).complete =
        true := by
  decide +kernel

/-- A revision after a deviation leaves the deviation in place. -/
theorem revision_after_deviation :
    (run config (towardJ ++
      [issue 2 farJ [.taxi gate] gate 30, seen farJ gate none .vacant 40])).status =
        .deviated 1 .target :=
  deviated_append towardJ_deviates _

/-- Revision 2 at the far side of K leaves the report of K outstanding, so its crossing back across
K deviates without that report and continues with it. -/
theorem report_across_revision :
    (run config (rerouted (issue 2 farK [.cross holdK crossK] holdK 25) |>.take 4 |>.append
      [seen farK holdK pointK (grantK 2 0) 30])).status = .deviated 4 .reportDue ∧
    (run config (rerouted (issue 2 farK [.cross holdK crossK] holdK 25) |>.take 4 |>.append
      [report 1 0 28, seen farK holdK pointK (grantK 2 0) 30])).complete = true := by
  decide +kernel

/-- A sighting after the goal deviates: no step remains. -/
theorem beyond_goal :
    (run config (trip ++ [seen gate farJ none .vacant 60])).status = .deviated 8 .beyond := by
  decide +kernel

/-! ## Grants read from the shared authority -/

/-- The plan of every episode crosses 31L at K behind a departure on 31L. -/
def setup : Authority.Setup Key :=
  ⟨field, fun _ => ⟨⟨pointK, aircraft, ground⟩, tower, ⟨r31, other, ⟨7⟩⟩⟩⟩

/-- The owner of 31L in the shared authority's table. -/
def slots (owner : Authority.Owner Key) : Runway → Option (Authority.Owner Key) :=
  fun r => if r = r31 then some owner else none

/-- A grant read from the shared authority serves the crossing at K when the strip's owner is the
crossing episode of the visit, and a departure reservation of 31L does not. -/
theorem shared_grants :
    (run config (atK pointK (readGrant setup (slots (.crossing (visit 1 0))) r31))).status =
      .tracking ∧
    (run config
      (atK pointK (readGrant setup (slots (.departure (visit 9 0) other ⟨7⟩)) r31))).status =
        .deviated 2 .grant ∧
    (run config (atK pointK (readGrant setup (slots (.crossing (visit 1 1))) r31))).status =
      .deviated 2 .grant := by
  decide +kernel

/-! ## Closure, gaps, and evidence -/

theorem closures :
    (run config [issue 1 ramp route gate 0,
      .moved ⟨aircraft, ⟨ramp, holdK, none⟩, true, .vacant, eye, 10⟩]).status =
        .deviated 1 .closed ∧
    (run config [issue 1 ramp route gate 0, seen ramp holdK none .vacant 10,
      .moved ⟨aircraft, ⟨holdK, farK, some pointK⟩, true, grantK 1 0, eye, 20⟩]).status =
        .deviated 2 .closed := by
  decide +kernel

/-- After a gap, a sighting that does not continue the route establishes no deviation. -/
def blind : List Record :=
  [issue 1 ramp route gate 0, seen ramp holdK none .vacant 10, .gap eye 15,
    seen holdJ farJ pointJ .vacant 40]

theorem gap_unknown : (run config blind).status = .unknown 2 .gap := by
  decide +kernel

theorem gap_no_deviation (k : Nat) (r : Reason) : (run config blind).status ≠ .deviated k r := by
  rw [gap_unknown]
  nofun

/-- A sighting of another aircraft, a sighting earlier than the record before it, and a completion
report of another aircraft's visit. -/
theorem evidence :
    (run config [issue 1 ramp route gate 0,
      .moved ⟨other, ⟨ramp, holdK, none⟩, false, .vacant, eye, 10⟩]).status = .unknown 1 .aircraft ∧
    (run config [issue 1 ramp route gate 5, seen ramp holdK none .vacant 4]).status =
      .unknown 1 .order ∧
    (run config [issue 1 ramp route gate 0, .reported ⟨other, 1, 0⟩ 5]).status =
      .unknown 1 .aircraft := by
  decide +kernel

/-- The trip without its first sighting: the sighting across K does not start at the ramp, which
implies a missing sighting, so progress becomes unknown there and no deviation is established. -/
theorem missing_sighting : (run config (trip.eraseIdx 1)).status = .unknown 1 .discontinuity := by
  decide +kernel

/-- Before any route, every movement deviates. -/
theorem no_route : (run config [seen ramp holdK none .vacant 10]).status = .deviated 0 .beyond := by
  decide +kernel

/-- Across K, back across K, and across K again.  When the two middle crossings go unrecorded, the
next sighting starts at the present vertex, so the contiguity check cannot reveal the missing
sightings, and the grant of the third visit deviates from the first.  The caller's gap record
for the lost coverage makes the result unknown instead.  The specification therefore assumes
complete coverage between gap records. -/
def loop : List Step :=
  [.taxi holdK, .cross farK crossK, .cross holdK crossK, .cross farK crossK]

theorem missed_loop :
    (run config [issue 1 ramp loop farK 0, seen ramp holdK none .vacant 10,
      seen holdK farK pointK (grantK 1 2) 50]).status = .deviated 2 .grant ∧
    (run config [issue 1 ramp loop farK 0, seen ramp holdK none .vacant 10, .gap eye 20,
      seen holdK farK pointK (grantK 1 2) 50]).status = .unknown 2 .gap := by
  decide +kernel

/-! ## 3-7-2(c) -/

/-- A site approved at time 5, with the taxi distance `d` from 31L at K to 4L at J. -/
def approved (approval : Option Nat) (d : Nat) : Site :=
  ⟨approval, fun p q => if p = pointK ∧ q = pointJ then some d else none⟩

/-- Boundaries of the criterion: 1300 feet qualifies and 1301 does not, approval at the time of
issue does not qualify, and neither does no approval or an unknown distance.  Two crossings of
31L, at K and at L, do not qualify even at a distance of 0. -/
theorem eligibility :
    eligible (approved (some 5) 1300) 15 [pointK, pointJ] = true ∧
    eligible (approved (some 5) 1301) 15 [pointK, pointJ] = false ∧
    eligible (approved (some 15) 1300) 15 [pointK, pointJ] = false ∧
    eligible (approved (some 14) 1300) 15 [pointK, pointJ] = true ∧
    eligible (approved none 0) 15 [pointK, pointJ] = false ∧
    eligible (approved (some 5) 1300) 15 [pointJ, pointK] = false ∧
    eligible ⟨some 5, fun _ _ => some 0⟩ 15 [pointK, pointL] = false ∧
    eligible ⟨some 5, fun _ _ => some 0⟩ 15 [pointK, pointJ] = true := by
  decide +kernel

/-- The aircraft completed K at 20 and J at 40. -/
def done : List Nat := [20, 40]

def crossings : List Point := [pointK, pointJ]

/-- Separate clearances: J cleared at 21, after K completed at 20, qualifies, and J cleared at 20
does not.  A clearance of K at 25 or at 20, when K completed at 20, does not, and one at 19
does.  One clearance of both crossings
qualifies under the exception at 1300 feet and fails at 1301 feet or without approval.  A
clearance that skips K, an empty clearance, and a log that names only K fail. -/
theorem clearances :
    clears (approved none 0) done 0 [⟨15, [pointK]⟩, ⟨21, [pointJ]⟩] crossings = true ∧
    clears (approved none 0) done 0 [⟨15, [pointK]⟩, ⟨20, [pointJ]⟩] crossings = false ∧
    clears (approved none 0) done 0 [⟨25, [pointK]⟩, ⟨30, [pointJ]⟩] crossings = false ∧
    clears (approved none 0) done 0 [⟨20, [pointK]⟩, ⟨21, [pointJ]⟩] crossings = false ∧
    clears (approved none 0) done 0 [⟨19, [pointK]⟩, ⟨21, [pointJ]⟩] crossings = true ∧
    clears (approved (some 5) 1300) done 0 [⟨15, [pointK, pointJ]⟩] crossings = true ∧
    clears (approved (some 5) 1301) done 0 [⟨15, [pointK, pointJ]⟩] crossings = false ∧
    clears (approved none 1300) done 0 [⟨15, [pointK, pointJ]⟩] crossings = false ∧
    clears (approved none 0) done 0 [⟨15, [pointJ]⟩] crossings = false ∧
    clears (approved none 0) done 0 [⟨15, []⟩, ⟨15, [pointK]⟩, ⟨21, [pointJ]⟩] crossings = false ∧
    ¬ Cleared (approved none 0) done [⟨15, [pointK]⟩] crossings :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd h.1 (by decide +kernel)⟩

/-- The single clearances of the trip meet 3-7-2(c) at any site, without the exception. -/
example (site : Site) : Cleared site done [⟨15, [pointK]⟩, ⟨21, [pointJ]⟩] crossings :=
  single_cleared site rfl (fun i cl h => by
    match i with
    | 0 => exact .inl rfl
    | 1 => cases h; exact .inr ⟨20, rfl, by decide⟩
    | _ + 2 => cases h) (fun i cl d h hd => by
    match i with
    | 0 => cases h; cases hd; decide
    | 1 => cases h; cases hd; decide
    | _ + 2 => cases h)

theorem multiple_cleared :
    Cleared (approved (some 5) 1300) done [⟨15, [pointK, pointJ]⟩] crossings :=
  ⟨rfl, clears_iff.mp (by decide +kernel)⟩

/-- The exception grants no movement.  One eligible clearance names both crossings, which meets
3-7-2(c) as read here, but the aircraft crosses J before the completion report of K, and the
monitor reports the crossing at J.  With the report, J still needs its own grant: a grant of 4L
to K's visit does not serve it. -/
theorem exception_grants_nothing :
    Cleared (approved (some 5) 1300) done [⟨15, [pointK, pointJ]⟩] crossings ∧
    (run config unreported).status = .deviated 4 .reportDue ∧
    (run config [issue 1 ramp route gate 0, seen ramp holdK none .vacant 10,
      seen holdK farK pointK (grantK 1 0) 20, report 1 0 25, seen farK holdJ none .vacant 30,
      seen holdJ farJ pointJ (.crossing (visit 1 0) pointJ) 40]).status = .deviated 5 .grant :=
  ⟨multiple_cleared, by decide +kernel, by decide +kernel⟩

end Demos.ATC.Taxi.Cases
