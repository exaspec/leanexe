module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Facilities

/-! 14 CFR 139.305, 139.307, 139.309, and 139.311.  The caller supplies each applicable
area, point, object, installation and measurement in the stated units.  The judgments refer to
complete evidence and the approved method for that item. -/

/-- 139.305(a) and 139.307(a).  Each covered area. -/
def Care (approved maintained promptRepair : Prop) : Prop :=
  approved ∧ maintained ∧ promptRepair

/-- 139.305(a)(1).  Absolute difference at one pavement edge in thousandths of an inch. -/
def Edge (difference : Nat) : Prop :=
  difference ≤ 3000

/-- 139.305(a)(2).  Depth and enclosing circle diameter in thousandths of an inch.  Slope from a point to
    the nearest lip in thousandths of a degree.  Check all points or a certified worst case. -/
def Hole (depth angle diameter : Nat) : Prop :=
  (depth > 3000 ∨ 45000 ≤ angle) → diameter ≤ 5000

/-- 139.305(a)(3,6).  Each input concerns the entire selected section. -/
def Paving (controlSafe noLooseMaterial drained noHazardousPonding : Prop) : Prop :=
  controlSafe ∧ noLooseMaterial ∧ drained ∧ noHazardousPonding

/-- 139.305(a)(4–5,b).  One accumulation or cleaning activity.  The exception covers snow and ice and
    their control, including associated materials. -/
def Material (winter contaminant prompt practicable solvent soon directions : Prop) : Prop :=
  ¬winter → (contaminant → prompt ∧ practicable) ∧ (solvent → soon ∧ directions)

/-- 139.307(a)(1).  Horizontal distance and vertical descent in the same units, at each downhill slope
    from an unpaved full-strength edge. -/
def Slope (horizontal descent : Nat) : Prop :=
  2 * descent ≤ horizontal

/-- 139.307(a)(2,3,5).  Crown or grade, compaction, stability, and removal of debris and foreign objects.
    -/
def Unpaved (drainage compacted stable removal : Prop) : Prop :=
  drainage ∧ compacted ∧ stable ∧ removal

/-- 139.307(a)(4).  Depth in thousandths of an inch.  The caller supplies both possible effects of the
    breadth. -/
def Depression (depth : Nat) (directional damage : Prop) : Prop :=
  ¬ (3000 < depth ∧ (directional ∨ damage))

/-- 139.309(a).  One safety area dimension with a known basis.  Use basis 1 for an unchanged qualifying
    area as of December 31, 1987, or 2 for qualifying work begun from January 1, 1988. -/
def Dimension (basis old authorized measured : Nat) : Prop :=
  (basis = 1 → old ≤ measured) ∧ (basis = 2 → authorized ≤ measured)

/-- 139.309(b)(1–3).  Support under dry conditions includes occasional passage without major aircraft
    damage. -/
def SafetyArea (cleared graded freeOfHazards drained snowEquipment fireEquipment occasionalPassage :
    Prop) : Prop :=
  cleared ∧ graded ∧ freeOfHazards ∧ drained ∧ snowEquipment ∧ fireEquipment ∧ occasionalPassage

/-- 139.309(b)(4).  One object in a safety area.  The caller evaluates practicability of the mounting and
    height.  The frangible point height is in thousandths of an inch above grade. -/
def Fixture (necessary mounting low : Prop) (point : Nat) : Prop :=
  necessary ∧ mounting ∧ low ∧ point ≤ 3000

/-- 139.311(a).  Each category includes maintenance.  Edge markings apply where appropriate. -/
def Marking (authorized minima centerline edges holds ils : Prop) : Prop :=
  authorized ∧ minima ∧ centerline ∧ edges ∧ holds ∧ ils

/-- 139.311(b)(1).  One maintained sign system. -/
def Signs (authorized routes holds ils : Prop) : Prop :=
  authorized ∧ routes ∧ holds ∧ ils

/-- 139.311(b)(2–3,g).  Present-day classes 1 through 4.  Class III has an illumination requirement for
    holding position and ILS signs only.  Check one required sign. -/
def SignLight (category : Nat) (route exception internal : Prop) : Prop :=
  ¬exception ∧ (category ≠ 3 ∨ ¬route) → internal

/-- 139.311(c).  Air carrier operations.  Darkness uses solar depression in thousandths of a degree.  The
    Alaska visibility input concerns a prominent unlighted object at three statute miles. -/
def Illumination (night belowVFR alaska visible : Prop) (depression : Nat) (system : Prop) : Prop :=
  night ∨ belowVFR ∨ alaska ∧ (¬visible ∨ depression > 6000) → system

/-- 139.311(c)(2).  Each alternative is a taxiway system. -/
def TaxiLights (centerLights centerReflectors edgeLights edgeReflectors : Prop) : Prop :=
  centerLights ∨ centerReflectors ∨ edgeLights ∨ edgeReflectors

/-- 139.311(c)(1–5).  When required.  Outside means another entity provides or maintains the approach
    lighting. -/
def Lights (authorized runway taxiway beacon approach outside obstructions : Prop) : Prop :=
  authorized ∧ runway ∧ taxiway ∧ beacon ∧ (¬outside → approach) ∧ obstructions

/-- 139.311(d).  Correct defects by cleaning, replacement or repair.  Check one item. -/
def Upkeep (corrected unobscured visible accurate : Prop) : Prop :=
  corrected ∧ unobscured ∧ visible ∧ accurate

/-- 139.311(e).  Adjustment or shielding covers all lighting on the airport. -/
def Interference (protectATC protectAircraft : Prop) : Prop :=
  protectATC ∧ protectAircraft

end Demos.ATC.Facilities
