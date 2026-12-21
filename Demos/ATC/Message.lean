module

public import Demos.ATC.Safety

@[expose] public section

/-! A fixed plan and a message use the same ten identity fields.  A passage
has two runway fields because the departure and the observed point can differ.
The decoder embeds each word as a natural number without truncation. -/

namespace Demos.ATC.Stream

structure Fields where
  airport : UInt64
  strip : UInt64
  point : UInt64
  aircraft : UInt64
  issuer : UInt64
  controller : UInt64
  departureAirport : UInt64
  departureStrip : UInt64
  departureAircraft : UInt64
  operation : UInt64
  deriving Repr

def Fields.words (w : Fields) : List UInt64 :=
  [w.airport, w.strip, w.point, w.aircraft, w.issuer, w.controller,
    w.departureAirport, w.departureStrip, w.departureAircraft, w.operation]

namespace Fields

def runway (w : Fields) : Runway := ⟨⟨w.airport.toNat⟩, ⟨w.strip.toNat⟩⟩
def location (w : Fields) : Point := ⟨w.runway, ⟨w.point.toNat⟩⟩
def crossing (w : Fields) : Crossing := ⟨w.location, ⟨w.aircraft.toNat⟩, ⟨w.issuer.toNat⟩⟩

def departure (w : Fields) : Departure :=
  ⟨⟨⟨w.departureAirport.toNat⟩, ⟨w.departureStrip.toNat⟩⟩,
    ⟨w.departureAircraft.toNat⟩, ⟨w.operation.toNat⟩⟩

def plan (w : Fields) : Plan := ⟨w.crossing, ⟨w.controller.toNat⟩, w.departure⟩

theorem plan_injective {x y : Fields} : x.plan = y.plan ↔ x = y := by
  cases x
  cases y
  simp [plan, crossing, location, runway, departure, UInt64.toNat_inj]
  grind

/-- The caller supplies the airport name and membership of this assignment
in the immutable table.  The module checks the other plan conditions. -/
def Table (w : Fields) (a : Airport) (site active : UInt64) : Prop :=
  site.toNat = a.name.key ∧ (active = 1 ↔ w.plan.assignment ∈ a.active)

def valid (w : Fields) (site active : UInt64) : Bool :=
  w.airport == site && active == 1 && w.controller != w.issuer &&
    w.departureAirport == w.airport && w.departureStrip == w.strip &&
    w.aircraft != w.departureAircraft

theorem valid_iff {w : Fields} {a : Airport} {site active : UInt64}
    (table : w.Table a site active) : w.valid site active ↔ w.plan.Valid a := by
  obtain ⟨key, mem⟩ := table
  unfold Plan.Valid
  rw [← mem]
  rcases a with ⟨⟨name⟩, assignments⟩
  change site.toNat = name at key
  subst name
  simp [valid, plan, crossing, location, runway, departure, UInt64.toNat_inj, and_assoc]

def samePoint (w x : Fields) : Bool :=
  w.airport == x.airport && w.strip == x.strip && w.point == x.point

def sameCrossing (w x : Fields) : Bool :=
  w.samePoint x && w.aircraft == x.aircraft && w.issuer == x.issuer

def sameDeparture (w x : Fields) : Bool :=
  w.departureAirport == x.departureAirport && w.departureStrip == x.departureStrip &&
    w.departureAircraft == x.departureAircraft && w.operation == x.operation

def samePlan (w x : Fields) : Bool :=
  w.sameCrossing x && w.controller == x.controller && w.sameDeparture x

def sameHold (w x : Fields) : Bool :=
  w.aircraft == x.aircraft && w.airport == x.airport && w.strip == x.strip

def nextDeparture (w x : Fields) : Bool :=
  w.departureAirport == x.airport && w.departureStrip == x.strip && w.operation != x.operation

theorem samePoint_eq (w x : Fields) : w.samePoint x = decide (w.location = x.location) := by
  rw [Bool.eq_iff_iff]
  simp [samePoint, location, runway, UInt64.toNat_inj, and_assoc]

theorem sameCrossing_eq (w x : Fields) :
    w.sameCrossing x = decide (w.crossing = x.crossing) := by
  rw [Bool.eq_iff_iff]
  simp [sameCrossing, samePoint_eq, crossing, UInt64.toNat_inj, and_assoc]

theorem sameDeparture_eq (w x : Fields) :
    w.sameDeparture x = decide (w.departure = x.departure) := by
  rw [Bool.eq_iff_iff]
  simp [sameDeparture, departure, UInt64.toNat_inj, and_assoc]

theorem samePlan_eq (w x : Fields) : w.samePlan x = decide (w.plan = x.plan) := by
  rw [Bool.eq_iff_iff]
  simp [samePlan, sameCrossing_eq, sameDeparture_eq, plan,
    UInt64.toNat_inj, and_assoc]

theorem sameHold_eq (w x : Fields) :
    w.sameHold x = decide ((⟨w.aircraft.toNat⟩ : Aircraft) = x.plan.crossing.aircraft ∧
      w.runway = x.plan.crossing.point.runway) := by
  rw [Bool.eq_iff_iff]
  simp [sameHold, plan, crossing, location, runway, UInt64.toNat_inj, and_assoc]

theorem nextDeparture_iff (w x : Fields) :
    w.nextDeparture x ↔
      w.departure.runway = x.plan.crossing.point.runway ∧
      w.departure.operation ≠ x.plan.behind.operation := by
  simp [nextDeparture, plan, crossing, location, runway, departure, UInt64.toNat_inj, and_assoc]

end Fields

/-- Only the fields of the selected message have meaning.  An unknown
operation or a malformed crossing condition records a loss of evidence. -/
def decode (op condition : UInt64) (w : Fields) : Input :=
  if op = 1 then .observe (.verbalCross w.plan)
  else if op = 2 then .observe .withdraw
  else if op = 3 then .observe (.passed w.departure w.location)
  else if op = 4 then .observe (.observedTurn w.departure)
  else if op = 5 then .observe (.holdShort ⟨w.aircraft.toNat⟩ w.runway)
  else if op = 6 then .observe (.readback ⟨w.aircraft.toNat⟩ w.runway)
  else if op = 7 then .observe (.clear w.crossing)
  else if op = 8 ∧ condition ≤ 1 then .propose (.cross w.crossing (condition == 1))
  else if op = 9 then .propose .reportComplete
  else if op = 10 then .propose (.reserveDeparture w.departure)
  else .observe .gap

theorem decode_gap (op condition : UInt64) (w : Fields)
    (bad : op = 0 ∨ 10 < op ∨ op = 8 ∧ 1 < condition) :
    decode op condition w = .observe .gap := by
  unfold decode
  repeat' first | rfl | split
  all_goals
    simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      UInt64.toNat_ofNat] at *
    omega

end Demos.ATC.Stream
