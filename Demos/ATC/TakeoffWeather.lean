module

@[expose] public section

/-! Tests of single provisions for a takeoff under instrument flight rules from a civil airport,
under 14 CFR 91.175(f) and (h), 121.651(a), 125.381(a)(1), and 135.225(a)(1), (g), (h), and (i).
Each test judges one provision at the instant of takeoff from facts that the host supplies: the
flight rules, the airport, the approved operating limitations and operations specifications, any
overriding authorization, the applicable part, the reported weather and its source, and which
tests apply.  The tests claim neither a clearance nor that the takeoff is lawful overall.

Each predicate below states a provision's condition over propositions and natural numbers,
except that the weather condition of 121.651(a) is the conjunction of `Weather121` with
`Approved`, and that of 135.225 the conjunction of `Takeoff135` with `Approved`: `Approved` is the
separate test of the report's source that 121.651(a) and 135.225(a)(1) require.  Weather minima
and visibilities are in eighths of a statute mile, runway visual range in feet, and engine counts
are natural numbers.  The host decides which approvals other than those named here control a
takeoff; a predicate that takes a fact as given, such as compliance with a selected minimum, takes
it as the host supplies it.

Each test judges its provision's condition for an operation that the host places in the
provision's scope.  The tests read nothing about that scope, except that the test of
91.175(f)(4) reads the part and answers only for the parts that (f)(4) names.  `Scope` and
`Scope4` decide the scope of 91.175(f); the host decides the scope of 121.651(a) (an airplane
under IFR under part 121 at the start of the takeoff), of 125.381(a)(1) (an airplane under IFR
under part 125), and of 135.225 (an aircraft under IFR under part 135). -/

namespace Demos.ATC.TakeoffWeather

/-- The part under which the aircraft is operated: 91 for none of the parts that 91.175(f)
names. -/
inductive Part where
  | p91 | p121 | p125 | p129 | p135
  deriving DecidableEq, Repr

/-! ## 91.175(f) -/

/-- The scope of 91.175(f)(1) through (3): an operation under part 121, 125, 129, or 135, under IFR,
from a civil airport. -/
def Scope (part : Part) (ifr civil : Prop) : Prop :=
  (part = .p121 ∨ part = .p125 ∨ part = .p129 ∨ part = .p135) ∧ ifr ∧ civil

/-- The scope of 91.175(f)(4): an operation under part 121, 129, or 135, under IFR, from a civil
airport. -/
def Scope4 (part : Part) (ifr civil : Prop) : Prop :=
  (part = .p121 ∨ part = .p129 ∨ part = .p135) ∧ ifr ∧ civil

/-- 91.175(f)(1) and (2), for an operation in `Scope`.  Where part 97 prescribes takeoff minimums
for the airport, the reported weather at takeoff meets them or an FAA authorization under (1)
governs.  Where none are prescribed, the visibility is at least 1 statute mile for an aircraft
other than a helicopter with two engines or fewer, and at least one half statute mile for a
helicopter or an aircraft with more than two engines.  An authorization
under (1) does not remove this minimum. -/
def Minima (prescribed meets authorized helicopter : Prop) (engines visibility : Nat) : Prop :=
  (prescribed → meets ∨ authorized) ∧
    (¬prescribed → (¬helicopter ∧ engines ≤ 2 → 8 ≤ visibility) ∧
      (helicopter ∨ 2 < engines → 4 ≤ visibility))

/-- 91.175(f)(3), for an operation in `Scope` to which (3) applies.  Where part 97 publishes an
obstacle departure procedure for the runway, the pilot uses it or uses an alternative procedure
or route that ATC assigns.  The caller identifies any exception under (4) separately. -/
def Departure (published uses assigned : Prop) : Prop := published → uses ∨ assigned

/-- The parts that 91.175(f)(4) names. -/
inductive Part4 where
  | p121 | p129 | p135
  deriving DecidableEq, Repr

/-- 91.175(f)(4), for an operation in `Scope4`: the pilot uses an obstacle clearance or avoidance
procedure (`procedure`) that ensures compliance with the applicable performance operating
limitations: subpart I of part 121 or 135 under those parts (`subpartI`), and the requirements of
the operator's home State under part 129 (`homeState`).  `subpartI` and `homeState` are the
operator's judgments, which the host supplies, that the procedure the pilot uses ensures that
compliance.  An alternative procedure or route that ATC assigns (`assigned`) does not enter. -/
def Obstacle (part : Part4) (procedure subpartI homeState _assigned : Prop) : Prop :=
  procedure ∧ (part = .p121 ∨ part = .p135 → subpartI) ∧ (part = .p129 → homeState)

/-! ## 91.175(h) -/

/-- The conversion of 91.175(h) applies: an instrument approach procedure prescribes runway visual
range minimums for takeoff or landing, the runway visual range is not reported for the intended
runway, and the minimums are not Category II or III minimums. -/
def Conversion (prescribed reported categoryII : Prop) : Prop :=
  prescribed ∧ ¬reported ∧ ¬categoryII

/-- The table of 91.175(h): runway visual range in feet and ground visibility in eighths of a
statute mile. -/
def rvrTable : List (Nat × Nat) :=
  [(1600, 2), (2400, 4), (3200, 5), (4000, 6), (4500, 7), (5000, 8), (6000, 10)]

/-- A row of the table of 91.175(h). -/
def RvrRow (rvr visibility : Nat) : Prop := (rvr, visibility) ∈ rvrTable

instance (r v : Nat) : Decidable (RvrRow r v) := inferInstanceAs (Decidable (_ ∈ _))

/-- The measured ground visibility meets the converted minimum of a runway visual range in the
table. -/
def VisibilityMeets (rvr measured : Nat) : Prop := ∃ v, RvrRow rvr v ∧ v ≤ measured

/-- The runway visual range has a row in the table. -/
def HasRow (rvr : Nat) : Prop := ∃ v, RvrRow rvr v

/-! ## Parts 121, 125, and 135 -/

/-- The weather minimums of 121.651(a): the reported weather meets the takeoff minimums of the
certificate holder's operations specifications when they specify them for the airport, and those
of parts 91 and 97 otherwise.  An ATC clearance (`cleared`) does not enter.  The source of the
report is the separate test `Approved`. -/
def Weather121 (specified meetsSpecs meetsParts _cleared : Prop) : Prop :=
  (specified → meetsSpecs) ∧ (¬specified → meetsParts)

/-- 125.381(a)(1): the reported weather meets the certificate holder's operations
specifications.  An ATC clearance does not enter. -/
def Weather125 (meetsSpecs _cleared : Prop) : Prop := meetsSpecs

/-- The source of a weather report. -/
inductive Source where
  | service | serviceApproved | administratorApproved | other
  deriving DecidableEq, Repr

/-- 121.651(a) and 135.225(a)(1): the report comes from the National Weather Service, a source
that it approved, or a source that the Administrator approved. -/
def Approved (s : Source) : Prop := s ≠ .other

/-- 135.225(i): straight-in instrument approach procedures are authorized at the airport, the
reported weather is at or above the lowest straight-in landing minimums, no other restriction
applies, the wind at takeoff permits a straight-in approach to the runway, the associated ground
facilities and the related airborne equipment operate normally, and the certificate holder is
approved for such operations. -/
def StraightIn (authorized atOrAbove unrestricted wind facilities approved : Prop) : Prop :=
  authorized ∧ atOrAbove ∧ unrestricted ∧ wind ∧ facilities ∧ approved

/-- 135.225(g) and (h) with the alternative of (i).  Where part 97 prescribes takeoff minimums for
the airport, the reported weather meets the minimum that the host selects under (g); where none
are prescribed, it meets the minimum that the host selects under (h), or the alternative of (i)
holds.  The source of the report that 135.225(a)(1) requires is the separate test `Approved`. -/
def Takeoff135 (prescribed meetsSelected authorized atOrAbove unrestricted wind facilities
    approved : Prop) : Prop :=
  (prescribed → meetsSelected) ∧
    (¬prescribed → meetsSelected ∨
      StraightIn authorized atOrAbove unrestricted wind facilities approved)

/-! ## Decision procedures -/

instance (part : Part) (ifr civil : Prop) [Decidable ifr] [Decidable civil] :
    Decidable (Scope part ifr civil) := inferInstanceAs (Decidable (_ ∧ _))

instance (part : Part) (ifr civil : Prop) [Decidable ifr] [Decidable civil] :
    Decidable (Scope4 part ifr civil) := inferInstanceAs (Decidable (_ ∧ _))

instance (p m a h : Prop) [Decidable p] [Decidable m] [Decidable a] [Decidable h] (e v : Nat) :
    Decidable (Minima p m a h e v) := inferInstanceAs (Decidable (_ ∧ _))

instance (p u a : Prop) [Decidable p] [Decidable u] [Decidable a] :
    Decidable (Departure p u a) := inferInstanceAs (Decidable (_ → _))

instance (part : Part4) (p s h a : Prop) [Decidable p] [Decidable s] [Decidable h] :
    Decidable (Obstacle part p s h a) := inferInstanceAs (Decidable (_ ∧ _))

instance (p r c : Prop) [Decidable p] [Decidable r] [Decidable c] :
    Decidable (Conversion p r c) := inferInstanceAs (Decidable (_ ∧ _))

instance (s m p c : Prop) [Decidable s] [Decidable m] [Decidable p] :
    Decidable (Weather121 s m p c) := inferInstanceAs (Decidable (_ ∧ _))

instance (m c : Prop) [Decidable m] : Decidable (Weather125 m c) := inferInstanceAs (Decidable m)

instance (s : Source) : Decidable (Approved s) := inferInstanceAs (Decidable (_ ≠ _))

instance (a b c d e f : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    [Decidable e] [Decidable f] : Decidable (StraightIn a b c d e f) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (r : Nat) : Decidable (HasRow r) :=
  decidable_of_iff (∃ p ∈ rvrTable, p.1 = r)
    ⟨fun ⟨⟨_, b⟩, h, (e : _ = r)⟩ => ⟨b, e ▸ h⟩, fun ⟨v, h⟩ => ⟨(r, v), h, rfl⟩⟩

instance (r m : Nat) : Decidable (VisibilityMeets r m) :=
  decidable_of_iff (∃ p ∈ rvrTable, p.1 = r ∧ p.2 ≤ m)
    ⟨fun ⟨⟨_, b⟩, h, (e : _ = r), (le : b ≤ m)⟩ => ⟨b, e ▸ h, le⟩,
      fun ⟨v, h, le⟩ => ⟨(r, v), h, rfl, le⟩⟩

instance (p m a b c d e f : Prop) [Decidable p] [Decidable m] [Decidable a] [Decidable b]
    [Decidable c] [Decidable d] [Decidable e] [Decidable f] :
    Decidable (Takeoff135 p m a b c d e f) := inferInstanceAs (Decidable (_ ∧ _))

end Demos.ATC.TakeoffWeather
