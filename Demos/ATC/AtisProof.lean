module

public import Demos.ATC.Atis

@[expose] public section

namespace Demos.ATC.Atis

theorem letter_exact (first last previous gap proposed : UInt64) :
    Assessment.Reply (1 ≤ first ∧ first ≤ 26 ∧ 1 ≤ last ∧ last ≤ 26 ∧ 1 ≤ previous ∧ previous ≤ 26 ∧ 1 ≤
        proposed ∧ proposed ≤ 26)
      (Letter first.toNat last.toNat previous.toNat gap.toNat proposed.toNat)
      (letter first last previous gap proposed) := by
  unfold letter Letter
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj,
    UInt64.toNat_add, UInt64.reduceToNat] at hv ⊢
  simp at hv ⊢ <;> omega

theorem recording_exact (starts ends exceptionApplies checked : UInt64) :
    Assessment.Reply (starts ≤ 1 ∧ ends ≤ 1 ∧ exceptionApplies ≤ 1 ∧ checked ≤ 1)
      (Recording (starts = 1) (ends = 1) (exceptionApplies = 1) (checked = 1))
      (recording starts ends exceptionApplies checked) := by
  unfold recording Recording
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem replaceMessage_exact (newWeather worseBraking relevantChange replaced : UInt64) :
    Assessment.Reply (newWeather ≤ 1 ∧ worseBraking ≤ 1 ∧ relevantChange ≤ 1 ∧ replaced ≤ 1)
      (ReplaceMessage (newWeather = 1) (worseBraking = 1) (relevantChange = 1) (replaced = 1))
      (replaceMessage newWeather worseBraking relevantChange replaced) := by
  unfold replaceMessage ReplaceMessage
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem update_exact (allFrequencies known included : UInt64) :
    Assessment.Reply (allFrequencies ≤ 1 ∧ known ≤ 1 ∧ included ≤ 1)
      (Update (allFrequencies = 1) (known = 1) (included = 1))
      (update allFrequencies known included) := by
  unfold update Update
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem confirm_exact (correctCode asked : UInt64) :
    Assessment.Reply (correctCode ≤ 1 ∧ asked ≤ 1)
      (Confirm (correctCode = 1) (asked = 1))
      (confirm correctCode asked) := by
  unfold confirm Confirm
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem direct_exact (weather runway procedures notices conditions : UInt64) :
    Assessment.Reply (weather ≤ 1 ∧ runway ≤ 1 ∧ procedures ≤ 1 ∧ notices ≤ 1 ∧ conditions ≤ 1)
      (Direct (weather = 1) (runway = 1) (procedures = 1) (notices = 1) (conditions = 1))
      (direct weather runway procedures notices conditions) := by
  unfold direct Direct
  apply Assessment.evaluate
  intro hv
  rfl

theorem item_exact (directly rapid basic numbers acknowledged contained current changedBroadcast :
        UInt64) :
    Assessment.Reply (directly ≤ 1 ∧ rapid ≤ 1 ∧ basic ≤ 1 ∧ numbers ≤ 1 ∧ acknowledged ≤ 1 ∧ contained ≤
        1 ∧ current ≤ 1 ∧ changedBroadcast ≤ 1)
      (Item (directly = 1) (rapid = 1) (basic = 1) (numbers = 1) (acknowledged = 1) (contained = 1)
        (current = 1) (changedBroadcast = 1))
      (item directly rapid basic numbers acknowledged contained current changedBroadcast) := by
  unfold item Item
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem rapidChange_exact (rapid announced : UInt64) :
    Assessment.Reply (rapid ≤ 1 ∧ announced ≤ 1)
      (RapidChange (rapid = 1) (announced = 1))
      (rapidChange rapid announced) := by
  unfold rapidChange RapidChange
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem sky_exact (ceiling visibility included : UInt64) :
    Assessment.Reply (included ≤ 1)
      (Sky ceiling.toNat visibility.toNat (included = 1))
      (sky ceiling visibility included) := by
  unfold sky Sky
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem runways_exact (arrival instrumentMatches landingNamed departureOnly differs departureNamed :
        UInt64) :
    Assessment.Reply (arrival ≤ 1 ∧ instrumentMatches ≤ 1 ∧ landingNamed ≤ 1 ∧ departureOnly ≤ 1 ∧
        differs ≤ 1 ∧ departureNamed ≤ 1)
      (Runways (arrival = 1) (instrumentMatches = 1) (landingNamed = 1) (departureOnly = 1) (differs = 1)
        (departureNamed = 1))
      (runways arrival instrumentMatches landingNamed departureOnly differs departureNamed) := by
  unfold runways Runways
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem shortened_exact (temporary permanent days published warning word lengthFromNotice : UInt64) :
    Assessment.Reply (temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1 ∧ warning ≤ 1 ∧ word ≤ 1 ∧
        lengthFromNotice ≤ 1)
      (Shortened (temporary = 1) (permanent = 1) days.toNat (published = 1) (warning = 1) (word = 1)
        (lengthFromNotice = 1))
      (shortened temporary permanent days published warning word lengthFromNotice) := by
  unfold shortened Shortened
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem reminder_exact (days manager noIncrease holdReminder acknowledgment : UInt64) :
    Assessment.Reply (manager ≤ 1 ∧ noIncrease ≤ 1 ∧ holdReminder ≤ 1 ∧ acknowledgment ≤ 1)
      (Reminder days.toNat (manager = 1) (noIncrease = 1) (holdReminder = 1) (acknowledgment = 1))
      (reminder days manager noIncrease holdReminder acknowledgment) := by
  unfold reminder Reminder
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem issueInfo_exact (identification utc wind weather remarks approach closures notices hazards shear
        : UInt64) :
    Assessment.Reply (identification ≤ 1 ∧ utc ≤ 1 ∧ wind ≤ 1 ∧ weather ≤ 1 ∧ remarks ≤ 1 ∧ approach ≤ 1
        ∧ closures ≤ 1 ∧ notices ≤ 1 ∧ hazards ≤ 1 ∧ shear ≤ 1)
      (IssueInfo (identification = 1) (utc = 1) (wind = 1) (weather = 1) (remarks = 1) (approach = 1)
        (closures = 1) (notices = 1) (hazards = 1) (shear = 1))
      (issueInfo identification utc wind weather remarks approach closures notices hazards shear) := by
  unfold issueInfo IssueInfo
  apply Assessment.evaluate
  intro hv
  rfl

theorem illumination_exact (elapsed timeAndPlace altitude color direction : UInt64) :
    Assessment.Reply (timeAndPlace ≤ 1 ∧ altitude ≤ 1 ∧ color ≤ 1 ∧ direction ≤ 1)
      (Illumination elapsed.toNat (timeAndPlace = 1) (altitude = 1) (color = 1) (direction = 1))
      (illumination elapsed timeAndPlace altitude color direction) := by
  unfold illumination Illumination
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem alert_exact (nature location source timeKnown timeGiven diversion : UInt64) :
    Assessment.Reply (nature ≤ 1 ∧ location ≤ 1 ∧ source ≤ 1 ∧ timeKnown ≤ 1 ∧ timeGiven ≤ 1 ∧ diversion
        ≤ 1)
      (Alert (nature = 1) (location = 1) (source = 1) (timeKnown = 1) (timeGiven = 1) (diversion = 1))
      (alert nature location source timeKnown timeGiven diversion) := by
  unfold alert Alert
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Atis
