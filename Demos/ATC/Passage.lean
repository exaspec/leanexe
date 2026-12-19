module

public import Demos.ATC.Model

@[expose] public section

/-! An optional simulation model for passage evidence. All quantities are
exact rationals. The increasing axis points in the direction of departure.
The displacement bound covers elapsed time only. No prediction of a future
takeoff roll and no FAA distance or speed minimum enter this calculation. -/

namespace Demos.ATC

structure Sample where
  departure : Departure
  point : Point
  stationFt : Rat
  errorFt : Rat
  aftMaxFt : Rat
  crossingUpperFt : Rat
  ageMinSec : Rat
  ageMaxSec : Rat
  speedFloorFtSec : Rat
  deriving Repr

def Sample.Valid (s : Sample) : Prop :=
  s.departure.runway = s.point.runway ∧
  0 ≤ s.errorFt ∧ 0 ≤ s.aftMaxFt ∧ 0 ≤ s.ageMinSec ∧
  s.ageMinSec ≤ s.ageMaxSec ∧ 0 ≤ s.speedFloorFtSec

instance (s : Sample) : Decidable s.Valid := by
  unfold Sample.Valid
  infer_instance

/-- The position of a reference point on the aircraft as a function of
seconds since the measurement, the true observation age, projected distance
to the rearmost part now, and true station of the crossing. -/
structure Track where
  station : Rat → Rat
  age : Rat
  aft : Rat
  crossing : Rat

/-- The envelope is an assumption on *every* elapsed subinterval. A speed
sample at one instant does not establish this assumption. -/
structure Admitted (s : Sample) (x : Track) : Prop where
  atLeast : s.stationFt - s.errorFt ≤ x.station 0
  atMost : x.station 0 ≤ s.stationFt + s.errorFt
  ageMin : s.ageMinSec ≤ x.age
  ageMax : x.age ≤ s.ageMaxSec
  aftMin : 0 ≤ x.aft
  aftMax : x.aft ≤ s.aftMaxFt
  location : x.crossing ≤ s.crossingUpperFt
  progress : ∀ t u : Rat, 0 ≤ t → t ≤ u → u ≤ x.age →
    x.station t + (u - t) * s.speedFloorFtSec ≤ x.station u

def Track.Beyond (x : Track) : Prop :=
  x.crossing < x.station x.age - x.aft

def Sample.lowerAftStation (s : Sample) : Rat :=
  s.stationFt - s.errorFt + s.ageMinSec * s.speedFloorFtSec - s.aftMaxFt

/-- Treat equality and overlap as inconclusive. A failed check does not
establish that the aircraft has yet to pass. -/
def passage (s : Sample) : Option Observation :=
  if s.Valid ∧ s.crossingUpperFt < s.lowerAftStation then
    some (.passed s.departure s.point)
  else none

theorem lower_bound {s : Sample} {x : Track} (v : s.Valid) (h : Admitted s x) :
    s.lowerAftStation ≤ x.station x.age - x.aft := by
  obtain ⟨_, _, _, age, _, speed⟩ := v
  have step := h.progress 0 x.age Rat.le_refl (Rat.le_trans age h.ageMin) Rat.le_refl
  have mul := Rat.mul_le_mul_of_nonneg_right h.ageMin speed
  have start := h.atLeast
  have aft := h.aftMax
  unfold Sample.lowerAftStation
  grind

/-- A constant-speed boundary trajectory realizes the lower bound and
the largest crossing station simultaneously. -/
def boundary (s : Sample) : Track :=
  ⟨fun t => s.stationFt - s.errorFt + t * s.speedFloorFtSec,
    s.ageMinSec, s.aftMaxFt, s.crossingUpperFt⟩

theorem boundary_admitted {s : Sample} (v : s.Valid) : Admitted s (boundary s) := by
  obtain ⟨_, he, ha, _, ht, _⟩ := v
  constructor <;> simp [boundary] <;> grind

/-- Exact characterization within the admitted model. The explicit
validity conjunct rules out certificates on empty envelopes. -/
theorem passage_iff (s : Sample) (o : Observation) :
    passage s = some o ↔ s.Valid ∧ o = .passed s.departure s.point ∧
      ∀ x, Admitted s x → x.Beyond := by
  unfold passage
  split
  · rename_i yes
    obtain ⟨v, past⟩ := yes
    constructor
    · intro eq
      refine ⟨v, (Option.some.inj eq).symm, fun x hx => ?_⟩
      have lo := lower_bound v hx
      have hi := hx.location
      unfold Track.Beyond
      grind
    · rintro ⟨_, rfl, _⟩
      rfl
  · rename_i no
    constructor
    · intro eq
      contradiction
    · rintro ⟨v, _, beyond⟩
      exact (no ⟨v, beyond _ (boundary_admitted v)⟩).elim

end Demos.ATC
