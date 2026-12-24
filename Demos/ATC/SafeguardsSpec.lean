module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Safeguards

/-! Airport operator duties under 14 CFR 139.331, 139.333, 139.335, 139.341 and 139.343.
The caller supplies the scope, effective FAA determinations, judgments about adequacy, and
authorizations for the item under review.  Each applicable item and portion needs its own check. -/

/-- 139.331.  The assessment is for one object and the area within the holder's authority.  The FAA
    identifies the obstruction and determines whether an aeronautical study dispenses with treatment. -/
def Obstruction (jurisdiction identified study authorized removed marked lighted : Prop) : Prop :=
  jurisdiction ∧ identified ∧ ¬study → authorized ∧ (removed ∨ marked ∨ lighted)

/-- 139.333(a).  For a proposed facility on the airport, the Administrator supplies the determination
    about impairment of navigation or control facilities. -/
def AidConstruction (adverse authorized prevented : Prop) : Prop :=
  adverse → authorized ∧ prevented

/-- 139.333(b).  Protection against vandalism and theft of a navigation aid on the airport.  The caller
    distinguishes direct protection from assistance to another owner. -/
def AidSecurity (owned authorized protects assists : Prop) : Prop :=
  authorized ∧ (owned → protects) ∧ (¬owned → assists)

/-- 139.333(c).  Each item concerns the extent of the holder's power to prevent interruption of the
    specified signals. -/
def Signals (authorized visual electronic : Prop) : Prop :=
  authorized ∧ visual ∧ electronic

/-- 139.335(a)(1) and (b).  General safeguards cover inadvertent entry by unauthorized people and
    vehicles.  A compliant fence qualifies in the area subject to the applicable FAA and TSA security
    rules. -/
def PublicEntry (authorized people vehicles area compliantFence : Prop) : Prop :=
  (authorized ∧ people ∧ vehicles) ∨ (area ∧ compliantFence)

/-- 139.335(a)(2).  The caller establishes reasonable protection from aircraft blast for each class. -/
def Blast (authorized people property : Prop) : Prop :=
  authorized ∧ people ∧ property

/-- 139.341(a)(1)(i).  Applicability to one construction or unserviceable area.  Each location field
    includes adjacency to its specified area. -/
def WorkArea (construction unusable movement carrier : Prop) : Prop :=
  (construction ∨ unusable) ∧ (movement ∨ carrier)

/-- 139.341(a)(1)(ii).  Applicability to construction equipment and roadways that may affect safe
    movement of aircraft. -/
def WorkAccess (equipment road affects : Prop) : Prop :=
  (equipment ∨ road) ∧ affects

/-- 139.341(a)(1)(iii).  Applicability to the area beside a navigation aid when traversing it could
    impair the signal or cause the aid to fail. -/
def AidArea (adjacent degraded failure : Prop) : Prop :=
  adjacent ∧ (degraded ∨ failure)

/-- 139.341(a)(1).  Marking of the specified item when any listed condition applies. -/
def Marking (applies authorized marked : Prop) : Prop :=
  applies → authorized ∧ marked

/-- 139.341(a)(1).  The caller establishes the appropriateness of lighting independently of marking. -/
def Lighting (applies appropriate authorized lighted : Prop) : Prop :=
  applies ∧ appropriate → authorized ∧ lighted

/-- 139.341(a)(2).  The procedures address damage to all specified underground facilities.  Reviewing
    plans before construction is one example. -/
def Utilities (authorized procedures : Prop) : Prop :=
  authorized ∧ procedures

/-- 139.343.  Check one portion and proposed air carrier use.  The caller establishes whether inability
    to meet subpart D leaves the condition uncorrected, whether it makes this portion unsafe, and the
    scope of another authorization. -/
def Restriction (uncorrected affected authorized usePlanned : Prop) : Prop :=
  uncorrected ∧ affected ∧ ¬authorized → ¬usePlanned

end Demos.ATC.Safeguards
