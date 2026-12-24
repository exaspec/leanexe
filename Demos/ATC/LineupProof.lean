module

public import Demos.ATC.Lineup

@[expose] public section

namespace Demos.ATC.Lineup

theorem coexist_exact (conflict full ceiling visibility : UInt64) :
    Assessment.Reply (conflict ≤ 1 ∧ full ≤ 1)
      (Coexist (conflict = 1) (full = 1) ceiling.toNat visibility.toNat)
      (coexist conflict full ceiling visibility) := by
  unfold coexist Coexist
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem point_exact (intersection visible verified departures : UInt64) :
    Assessment.Reply (intersection ≤ 1 ∧ visible ≤ 1 ∧ verified ≤ 1 ∧ departures ≤ 1)
      (Point (intersection = 1) (visible = 1) (verified = 1) (departures = 1))
      (point intersection visible verified departures) := by
  unfold point Point
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem afterDark_exact (night intersection approved directive departures sole : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ intersection ≤ 1 ∧ approved ≤ 1 ∧ directive ≤ 1 ∧ departures ≤ 1 ∧ sole
        ≤ 1)
      (AfterDark (night = 1) (intersection = 1) (approved = 1) (directive = 1) (departures = 1) (sole =
        1))
      (afterDark night intersection approved directive departures sole) := by
  unfold afterDark AfterDark
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem concurrent_exact (day another staffed : UInt64) :
    Assessment.Reply (day ≤ 1 ∧ another ≤ 1 ∧ staffed ≤ 1)
      (Concurrent (day = 1) (another = 1) (staffed = 1))
      (concurrent day another staffed) := by
  unfold concurrent Concurrent
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem intersect_exact (navy across : UInt64) :
    Assessment.Reply (navy ≤ 1 ∧ across ≤ 1)
      (Intersect (navy = 1) (across = 1))
      (intersect navy across) := by
  unfold intersect Intersect
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem traffic_exact (issued landed takingOff visible : UInt64) :
    Assessment.Reply (issued ≤ 1 ∧ landed ≤ 1 ∧ takingOff ≤ 1 ∧ visible ≤ 1)
      (Traffic (issued = 1) (landed = 1) (takingOff = 1) (visible = 1))
      (traffic issued landed takingOff visible) := by
  unfold traffic Traffic
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem closest_exact (present flying departingInformed : UInt64) :
    Assessment.Reply (present ≤ 1 ∧ departingInformed ≤ 1)
      (Closest (present = 1) flying.toNat (departingInformed = 1))
      (closest present flying departingInformed) := by
  unfold closest Closest
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem adviseArrival_exact (present lineup informed : UInt64) :
    Assessment.Reply (present ≤ 1 ∧ lineup ≤ 1 ∧ informed ≤ 1)
      (AdviseArrival (present = 1) (lineup = 1) (informed = 1))
      (adviseArrival present lineup informed) := by
  unfold adviseArrival AdviseArrival
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem amend_exact (position delivery holdShort holdPosition : UInt64) :
    Assessment.Reply (position ≤ 2 ∧ delivery ≤ 1 ∧ holdShort ≤ 1 ∧ holdPosition ≤ 1)
      (Amend position.toNat (delivery = 1) (holdShort = 1) (holdPosition = 1))
      (amend position delivery holdShort holdPosition) := by
  unfold amend Amend
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem additional_exact (inPosition military cleared continueHold taxiOff : UInt64) :
    Assessment.Reply (inPosition ≤ 1 ∧ military ≤ 1 ∧ cleared ≤ 1 ∧ continueHold ≤ 1 ∧ taxiOff ≤ 1)
      (Additional (inPosition = 1) (military = 1) (cleared = 1) (continueHold = 1) (taxiOff = 1))
      (additional inPosition military cleared continueHold taxiOff) := by
  unfold additional Additional
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem location_exact (intersection mixed intersectionNamed endNamed : UInt64) :
    Assessment.Reply (intersection ≤ 1 ∧ mixed ≤ 1 ∧ intersectionNamed ≤ 1 ∧ endNamed ≤ 1)
      (Location (intersection = 1) (mixed = 1) (intersectionNamed = 1) (endNamed = 1))
      (location intersection mixed intersectionNamed endNamed) := by
  unfold location Location
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem lengthWords_exact (temporary permanent published fullLength shortenedAfter : UInt64) :
    Assessment.Reply (temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1 ∧ fullLength ≤ 1 ∧ shortenedAfter ≤
        1)
      (LengthWords (temporary = 1) (permanent = 1) (published = 1) (fullLength = 1) (shortenedAfter = 1))
      (lengthWords temporary permanent published fullLength shortenedAfter) := by
  unfold lengthWords LengthWords
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem priorCrossing_exact (complete noRoom noMarks cannotFinish named : UInt64) :
    Assessment.Reply (complete ≤ 1 ∧ noRoom ≤ 1 ∧ noMarks ≤ 1 ∧ cannotFinish ≤ 1 ∧ named ≤ 1)
      (PriorCrossing (complete = 1) (noRoom = 1) (noMarks = 1) (cannotFinish = 1) (named = 1))
      (priorCrossing complete noRoom noMarks cannotFinish named) := by
  unfold priorCrossing PriorCrossing
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem delay_exact (age additional : UInt64) :
    Assessment.Reply (additional ≤ 1)
      (Delay age.toNat (additional = 1))
      (delay age additional) := by
  unfold delay Delay
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem rolling_exact (heavy impliesRolling ashException : UInt64) :
    Assessment.Reply (heavy ≤ 1 ∧ impliesRolling ≤ 1 ∧ ashException ≤ 1)
      (Rolling (heavy = 1) (impliesRolling = 1) (ashException = 1))
      (rolling heavy impliesRolling ashException) := by
  unfold rolling Rolling
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem holdForWake_exact (small same heavy delayForWake : UInt64) :
    Assessment.Reply (small ≤ 1 ∧ same ≤ 1 ∧ heavy ≤ 1 ∧ delayForWake ≤ 1)
      (HoldForWake (small = 1) (same = 1) (heavy = 1) (delayForWake = 1))
      (holdForWake small same heavy delayForWake) := by
  unfold holdForWake HoldForWake
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Lineup
