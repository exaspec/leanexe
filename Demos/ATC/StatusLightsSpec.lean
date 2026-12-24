module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.StatusLights

/-! JO 7110.65BB, paragraph 3-4-19.  The caller projects two independent histories for a single system.
A lost-communication indication suspends reliance until a technical check and confirmation.
Switching off suspends operation until a technical return to service.  One observation may affect both.
The initial service evidence is explicit.  An ordinary power or communication indication is not a
technical release.  A clearance reissue has separate current-use requirements. -/

inductive Update where
  | other
  | suspend
  | confirm
  deriving DecidableEq

/-- The history starts with the most recent observation.  For each service condition
the most recent relevant record must be an affirmative one. -/
def Confirmed (h : List Update) : Prop :=
  ∃ newer older, h = newer ++ Update.confirm :: older ∧ ∀ x ∈ newer, x = Update.other

def Update.code : Update → UInt64
  | .other => 0
  | .suspend => 1
  | .confirm => 2

/-- 3-4-19(b,c).  One service condition.  Code 0 preserves it, 1 suspends it, and 2 records the
    applicable technical authorization. -/
def Current (previous : Prop) (change : Nat) : Prop :=
  change = 2 ∨ (previous ∧ change ≠ 1)

/-- 3-4-19(a).  Visual scan of the runway and an ASDE scan where visibility is partial. -/
def Scan (partialView visual asde : Prop) : Prop :=
  visual ∧ (partialView → asde)

/-- 3-4-19(a).  The report joins inability to accept with a RWSL indication.  All findings refer to the
    same examination. -/
def Shutdown (reported examined empty illuminated : Prop) : Prop :=
  reported ∧ examined ∧ empty ∧ illuminated

/-- 3-4-19(a).  The caller supplies records for this clearance only, with an observed shutdown following
    the examination and a current runway assessment. -/
def Reissue (required observedOff stillClear applicable : Prop) : Prop :=
  required ∧ observedOff ∧ stillClear ∧ applicable

/-- 3-4-19(b,c).  The system is operating, communication status permits reliance, and any shutdown has
    been resolved. -/
def Operational (powered trustworthy released : Prop) : Prop :=
  powered ∧ trustworthy ∧ released

/-- 3-4-19(d).  Adjustment corresponding to the requesting pilot. -/
def Requested (request adjusted : Prop) : Prop :=
  request → adjusted

end Demos.ATC.StatusLights
