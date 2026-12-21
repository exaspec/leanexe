module

public import Demos.ATC.Routing

@[expose] public section

/-! A synthetic airport with the runway 9/27, which a taxi circuit crosses at A and B, and a
parallel runway.  Keys are local to this fixture and describe no real airport. -/

namespace Demos.ATC.Routing.Cases

def site : Id .airport := ⟨7⟩
def strip : Runway := ⟨site, ⟨1⟩⟩
def parallel : Runway := ⟨site, ⟨2⟩⟩

def alpha : Point := ⟨strip, ⟨1⟩⟩
def bravo : Point := ⟨strip, ⟨2⟩⟩
def charlie : Point := ⟨strip, ⟨3⟩⟩

def tower : Position := ⟨1⟩
def ground : Position := ⟨2⟩

def airport : Airport :=
  ⟨site, [⟨alpha, tower, ground⟩, ⟨bravo, tower, ground⟩, ⟨charlie, tower, ground⟩]⟩

def ramp : Vertex := ⟨1⟩
def holdA : Vertex := ⟨2⟩
def northA : Vertex := ⟨3⟩
def junction : Vertex := ⟨4⟩
def holdB : Vertex := ⟨5⟩
def southB : Vertex := ⟨6⟩
def holdC : Vertex := ⟨7⟩
def beyond : Vertex := ⟨8⟩
def stand : Vertex := ⟨9⟩

/-- The hold at A lies south of the strip and the hold at B north of it.  The vertex before C
is marked for the parallel runway only.  No segment leaves the stand or the vertex beyond C. -/
def graph : Graph where
  airport := site
  segments := [⟨ramp, holdA, none⟩, ⟨holdA, northA, some alpha⟩, ⟨northA, junction, none⟩,
    ⟨northA, stand, none⟩,
    ⟨junction, holdB, none⟩, ⟨holdB, southB, some bravo⟩, ⟨southB, ramp, none⟩,
    ⟨junction, holdC, none⟩, ⟨holdC, beyond, some charlie⟩]
  holds := [(holdA, strip), (holdB, strip), (holdC, parallel)]

def crossA : RunwayCrossing := ⟨.low, ⟨alpha, tower, ground⟩⟩
def crossB : RunwayCrossing := ⟨.high, ⟨bravo, tower, ground⟩⟩

/-- The crossing at A names the runway 9 and the crossing at B names it 27. -/
theorem reciprocal_names : crossB.designator = crossA.designator.reciprocal := rfl

/-- From the ramp across the strip northbound at A, back southbound at B, and to the ramp. -/
def circuit : List Step :=
  [.taxi holdA, .cross northA crossA, .taxi junction, .taxi holdB, .cross southB crossB,
    .taxi ramp]

theorem circuit_twice :
    graph.airport = airport.name ∧ Route airport graph ramp (circuit ++ circuit) ramp
      [⟨holdA, crossA⟩, ⟨holdB, crossB⟩, ⟨holdA, crossA⟩, ⟨holdB, crossB⟩] :=
  validate_iff.mp (by decide +kernel)

/-- The stand is a sink.  The empty route there is accepted, and so is a route from the ramp that
crosses at A and ends there. -/
theorem sink_route :
    (∀ s ∈ graph.segments, s.source ≠ stand) ∧ graph.airport = airport.name ∧
      Route airport graph stand [] stand [] ∧
      Route airport graph ramp [.taxi holdA, .cross northA crossA, .taxi stand] stand
        [⟨holdA, crossA⟩] := by
  refine ⟨by decide +kernel, rfl, (validate_iff.mp ?_).2, (validate_iff.mp ?_).2⟩ <;>
    decide +kernel

/-- No segment has the endpoint 99, so the empty route there is no accepted route. -/
theorem unknown_endpoint :
    ¬ graph.HasVertex ⟨99⟩ ∧
      ∀ reqs, ¬ (graph.airport = airport.name ∧ Route airport graph ⟨99⟩ [] ⟨99⟩ reqs) :=
  ⟨by decide +kernel, validate_eq_none.mp (by decide +kernel)⟩

/-- The graph with a plain segment beside the crossing segment at A. -/
def labelled : Graph := { graph with segments := ⟨holdA, northA, none⟩ :: graph.segments }

/-- In `labelled`, a taxi step and a crossing step from the hold at A to the vertex north of it are
both accepted, and only the crossing step yields a requirement. -/
theorem labelled_edges :
    labelled.airport = airport.name ∧
      Route airport labelled ramp [.taxi holdA, .taxi northA] northA [] ∧
      Route airport labelled ramp [.taxi holdA, .cross northA crossA] northA [⟨holdA, crossA⟩] := by
  refine ⟨rfl, (validate_iff.mp ?_).2, (validate_iff.mp ?_).2⟩ <;> decide +kernel

/-- Runway 1 of airport 8 has the strip's runway key.  The graph and the table below list it at A,
so that only the airport of the point distinguishes it. -/
def foreignA : Point := ⟨⟨⟨8⟩, ⟨1⟩⟩, ⟨1⟩⟩
def foreign : RunwayCrossing := ⟨.low, ⟨foreignA, tower, ground⟩⟩

def aliasGraph : Graph :=
  { graph with
    segments := ⟨holdA, northA, some foreignA⟩ :: graph.segments
    holds := (holdA, foreignA.runway) :: graph.holds }

def aliasAirport : Airport := { airport with active := foreign.assignment :: airport.active }

/-- By `validate_eq_none`, for each of these proposals no requirement list meets both the check of
the graph's airport and `Route`.  In order: the graph checked against an airport of another name;
a step between vertices that no segment joins; a step against the direction of a segment; the
crossing segments at A and at C proposed as taxi steps; steps that end before the named end; the
circuit proposed from the junction; a crossing at C from a vertex marked for the parallel runway
only; the assignment at A with its positions exchanged; the segment at A proposed as a crossing at
B; the crossing at A proposed to the vertex after B; the aliased runway of another airport. -/
theorem rejected :
    validate { airport with name := ⟨8⟩ } graph ramp [.taxi holdA] holdA = none ∧
    validate airport graph ramp [.taxi holdA, .taxi junction] junction = none ∧
    validate airport graph holdA [.taxi ramp] ramp = none ∧
    validate airport graph ramp [.taxi holdA, .taxi northA] northA = none ∧
    validate airport graph junction [.taxi holdC, .taxi beyond] beyond = none ∧
    validate airport graph ramp [.taxi holdA] northA = none ∧
    validate airport graph junction circuit ramp = none ∧
    validate airport graph junction
      [.taxi holdC, .cross beyond ⟨.low, ⟨charlie, tower, ground⟩⟩] beyond = none ∧
    validate airport graph ramp
      [.taxi holdA, .cross northA ⟨.low, ⟨alpha, ground, tower⟩⟩] northA = none ∧
    validate airport graph ramp [.taxi holdA, .cross northA crossB] northA = none ∧
    validate airport graph ramp [.taxi holdA, .cross southB crossA] southB = none ∧
    validate aliasAirport aliasGraph ramp [.taxi holdA, .cross northA foreign] northA = none := by
  and_intros <;> decide +kernel

end Demos.ATC.Routing.Cases
