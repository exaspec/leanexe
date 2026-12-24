module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Intensity

/-! FAA JO 7110.65BB Change 3, section 3-4.  Visibility in thousandths of a mile.  Each normal call tests membership in a stated visibility or time band with the indicated level.  An unlisted condition requires a separate basis.  The caller verifies that a requested level exists on the installed system. -/

/-- Tables 3-4-1 and 3-4-7.  Three-step REIL, MALS, RAIL or ODALS.  Ordinary rows exclude daytime
    visibility over five miles. -/
def Three (night : Prop) (vis level : Nat) : Prop :=
  (¬night ∧ ((vis < 2000 ∧ level = 3) ∨ (2000 ≤ vis ∧ vis ≤ 5000 ∧ level = 2))) ∨
    (night ∧ ((vis < 1000 ∧ level = 3) ∨ (1000 ≤ vis ∧ vis < 3000 ∧ level = 2) ∨ (3000 ≤ vis ∧ level =
    1)))

/-- Tables 3-4-2 and 3-4-3.  Two or three VASI settings.  Period 0 day, 1 twilight, 2 other night.
    Twilight uses the middle step only with three settings. -/
def Slope (threeStep : Prop) (period level : Nat) : Prop :=
  (period = 0 ∧ ((threeStep ∧ level = 3) ∨ (¬threeStep ∧ level = 2))) ∨
    (period = 1 ∧ ((threeStep ∧ level = 2) ∨ (¬threeStep ∧ level = 1))) ∨
    (period = 2 ∧ level = 1)

/-- Table 3-4-4.  Normal setting of a five-step PAPI. -/
def Path (night : Prop) (level : Nat) : Prop :=
  (night → level = 3) ∧ (¬night → level = 4)

/-- Table 3-4-5.  Apply the starred row for visibility below one mile or runway visual range of at most
    6000 feet.  Levels 4 and 5 at night require a separate pilot request. -/
def Als (night : Prop) (vis : Nat) (hasRvr : Prop) (rvr level : Nat) : Prop :=
  let low := vis < 1000 ∨ (hasRvr ∧ rvr ≤ 6000)
  (¬night ∧ ((low ∧ level = 5) ∨ (¬low ∧ ((vis < 3000 ∧ level = 4) ∨
    (3000 ≤ vis ∧ vis < 5000 ∧ level = 3) ∨ (5000 ≤ vis ∧ vis < 7000 ∧ level = 2))))) ∨
    (night ∧ ((low ∧ level = 3) ∨ (¬low ∧ ((vis ≤ 3000 ∧ level = 2) ∨ (3000 < vis ∧ level = 1)))))

/-- Table 3-4-6.  Two-step MALS or ODALS and single-step RAIL.  RAIL applies only where installed. -/
def Rail (night : Prop) (vis : Nat) (high fitted railOn : Prop) : Prop :=
  ((vis < 3000 ∧ high) ∨ (night ∧ 3000 ≤ vis ∧ ¬high)) ∧ (fitted → (railOn ↔ high))

/-- Notes to tables 3-4-6 and 3-4-7.  Part-time tower unstaffed in darkness without duplicate controls at
    the associated flight service station. -/
def Unstaffed (threeStep linkAvailable activated : Prop) (level : Nat) : Prop :=
  (¬threeStep → level = 1) ∧ (threeStep ∧ linkAvailable → activated) ∧
    (threeStep ∧ ¬linkAvailable → level = 2)

/-- Tables 3-4-8 and 3-4-9.  For table 8 the caller establishes the applicable RVR equivalence.  Table 9
    uses visibility. -/
def High (night : Prop) (vis level : Nat) : Prop :=
  (¬night ∧ ((vis < 1000 ∧ level = 5) ∨ (1000 ≤ vis ∧ vis < 2000 ∧ level = 4) ∨
    (2000 ≤ vis ∧ vis < 3000 ∧ level = 3))) ∨
    (night ∧ ((vis < 1000 ∧ level = 4) ∨ (1000 ≤ vis ∧ vis < 3000 ∧ level = 3) ∨
      (3000 ≤ vis ∧ vis ≤ 5000 ∧ level = 2) ∨ (5000 < vis ∧ level = 1)))

/-- Table 3-4-10.  Medium intensity runway lights.  The middle band includes three miles. -/
def Medium (night : Prop) (vis level : Nat) : Prop :=
  (night ∧ ((vis < 1000 ∧ level = 3) ∨ (1000 ≤ vis ∧ vis ≤ 3000 ∧ level = 2) ∨
    (3000 < vis ∧ level = 1))) ∨
    (¬night ∧ ((vis < 2000 ∧ level = 3) ∨ (2000 ≤ vis ∧ vis ≤ 3000 ∧ level = 2)))

/-- Tables 3-4-11 through 3-4-13.  Kind 1, 2, or 3 for one, three, or five steps.  Checks the regular
    listed setting. -/
def Taxi (kind : Nat) (night : Prop) (vis level : Nat) : Prop :=
  (kind = 1 ∧ (night ∨ vis < 1000) ∧ level = 1) ∨
    (kind = 2 ∧ ((¬night ∧ vis < 1000 ∧ level = 3) ∨ (night ∧ vis < 1000 ∧ level = 2) ∨
      (night ∧ 1000 ≤ vis ∧ level = 1))) ∨
    (kind = 3 ∧ ((¬night ∧ vis < 1000 ∧ level = 5) ∨ (night ∧ vis < 1000 ∧ level = 4) ∨
      (night ∧ 1000 ≤ vis ∧ level = 3)))

/-- 3-4-2 through 3-4-4, 3-4-6, 3-4-8, 3-4-11, 3-4-12, 3-4-14, 3-4-16.  Tables numbered 1–13.  Proposed
    departure from the table.  The caller supplies the basis for this particular level, not just the
    existence of an exception. -/
def Exceptional (table : Nat) (night : Prop) (level : Nat) (directive requested necessary contrary :
    Prop) : Prop :=
  (requested ∨ (directive ∧ table ≠ 9 ∧ table ≠ 10) ∨ (5 ≤ table ∧ necessary ∧ ¬contrary)) ∧
    (table = 5 ∧ night ∧ 4 ≤ level → requested)

end Demos.ATC.Intensity
