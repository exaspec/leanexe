module

public import Demos.ATC.Lahso

@[expose] public section

namespace Demos.ATC.Lahso

theorem band_exact (e : UInt64) :
    (elevationBand e).toNat = min 7 (e.toNat / 1000) := by
  unfold elevationBand
  simp only [UInt64.lt_iff_toNat_lt]
  repeat' split
  all_goals simp at * <;> omega

theorem feet_exact {g : UInt64} (e specific : UInt64) (hg : g ≤ 10) :
    (if g = 10 then specific else feetNeeded g (elevationBand e)).toNat =
      need g.toNat e.toNat specific.toNat := by
  have all : ∀ i : Fin 10, ∀ j : Fin 8,
      (feetNeeded (UInt64.ofNat i) (UInt64.ofNat j)).toNat = minimum i j := by
    decide +kernel
  unfold need
  by_cases eq : g = 10
  · simp [eq]
  have small : g.toNat < 10 := by
    rw [UInt64.le_iff_toNat_le] at hg
    simp only [← UInt64.toNat_inj] at eq
    simp at hg eq
    omega
  have sb : (elevationBand e).toNat < 8 := by rw [band_exact]; omega
  simp only [eq, ↓reduceIte, show g.toNat ≠ 10 by omega]
  rw [← band_exact]
  simpa only [UInt64.ofNat_toNat] using all ⟨g.toNat, small⟩ ⟨_, sb⟩

theorem lengthTest_exact (g e specific measured published lda : UInt64) :
    Assessment.Reply (g ≤ 10 ∧ published ≤ 1)
      (LengthTest g.toNat e.toNat specific.toNat measured.toNat (published = 1) lda.toNat)
      (lengthTest g e specific measured published lda) := by
  unfold lengthTest LengthTest
  apply Assessment.evaluate
  intro hv
  have h := feet_exact e specific hv.1
  simp only [ne_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at hv ⊢
  simp only [h]
  simp only [← UInt64.toNat_inj] at ⊢
  simp at hv ⊢ <;> omega

theorem longDistance_exact (g e specific letter : UInt64) :
    Assessment.Reply (g ≤ 10 ∧ letter ≤ 1)
      (LongDistance g.toNat e.toNat specific.toNat (letter = 1))
      (longDistance g e specific letter) := by
  unfold longDistance LongDistance
  apply Assessment.evaluate
  intro hv
  have h := feet_exact e specific hv.1
  simp only [UInt64.le_iff_toNat_le, h] at hv ⊢
  simp only [← UInt64.toNat_inj] at ⊢
  simp at hv ⊢ <;> omega

theorem configuration_exact (approved listed agreement eligible adverse : UInt64) :
    Assessment.Reply (approved ≤ 1 ∧ listed ≤ 1 ∧ agreement ≤ 1 ∧ eligible ≤ 1 ∧ adverse ≤ 1)
      (Configuration (approved = 1) (listed = 1) (agreement = 1) (eligible = 1) (adverse = 1))
      (configuration approved listed agreement eligible adverse) := by
  unfold configuration Configuration
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem geometry_exact (departure distance procedure : UInt64) :
    Assessment.Reply (departure ≤ 1 ∧ procedure ≤ 1)
      (Geometry (departure = 1) distance.toNat (procedure = 1))
      (geometry departure distance procedure) := by
  unfold geometry Geometry
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem condition_exact (dry clean belowGood : UInt64) :
    Assessment.Reply (dry ≤ 1 ∧ clean ≤ 1 ∧ belowGood ≤ 1)
      (Condition (dry = 1) (clean = 1) (belowGood = 1))
      (condition dry clean belowGood) := by
  unfold condition Condition
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem wind_exact (tail tenths : UInt64) :
    Assessment.Reply (tail ≤ 1)
      (Wind (tail = 1) tenths.toNat)
      (wind tail tenths) := by
  unfold wind Wind
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem resume_exact (reported elapsed broadcast removed : UInt64) :
    Assessment.Reply (reported ≤ 1 ∧ broadcast ≤ 1 ∧ removed ≤ 1)
      (Resume (reported = 1) elapsed.toNat (broadcast = 1) (removed = 1))
      (resume reported elapsed broadcast removed) := by
  unfold resume Resume
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem guidance_exact (carrier night electronic visual : UInt64) :
    Assessment.Reply (carrier ≤ 1 ∧ night ≤ 1 ∧ electronic ≤ 1 ∧ visual ≤ 1)
      (Guidance (carrier = 1) (night = 1) (electronic = 1) (visual = 1))
      (guidance carrier night electronic visual) := by
  unfold guidance Guidance
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem weather_exact (carrier visual special ceiling visibility ceilingMin visibilityMin : UInt64) :
    Assessment.Reply (carrier ≤ 1 ∧ visual ≤ 1 ∧ special ≤ 1)
      (Weather (carrier = 1) (visual = 1) (special = 1) ceiling.toNat visibility.toNat ceilingMin.toNat
        visibilityMin.toNat)
      (weather carrier visual special ceiling visibility ceilingMin visibilityMin) := by
  unfold weather Weather
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem point_exact (points markings bothInstalled working lights : UInt64) :
    Assessment.Reply (markings ≤ 1 ∧ bothInstalled ≤ 1 ∧ working ≤ 2 ∧ lights ≤ 1)
      (Point points.toNat (markings = 1) (bothInstalled = 1) working.toNat (lights = 1))
      (point points markings bothInstalled working lights) := by
  unfold point Point
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem bar_exact (carrier night signOut on failed : UInt64) :
    Assessment.Reply (carrier ≤ 1 ∧ night ≤ 1 ∧ signOut ≤ 1 ∧ on ≤ 1)
      (Bar (carrier = 1) (night = 1) (signOut = 1) (on = 1) failed.toNat)
      (bar carrier night signOut on failed) := by
  unfold bar Bar
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem broadcast_exact (mode named on : UInt64) :
    Assessment.Reply (mode ≤ 2 ∧ named ≤ 1 ∧ on ≤ 1)
      (Broadcast mode.toNat (named = 1) (on = 1))
      (broadcast mode named on) := by
  unfold broadcast Broadcast
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem crew_exact (student experimental helicopter requested : UInt64) :
    Assessment.Reply (student ≤ 1 ∧ experimental ≤ 1 ∧ helicopter ≤ 1 ∧ requested ≤ 1)
      (Crew (student = 1) (experimental = 1) (helicopter = 1) (requested = 1))
      (crew student experimental helicopter requested) := by
  unfold crew Crew
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem announcement_exact (atis announced closed previous timely : UInt64) :
    Assessment.Reply (atis ≤ 1 ∧ announced ≤ 1 ∧ closed ≤ 1 ∧ previous ≤ 1 ∧ timely ≤ 1)
      (Announcement (atis = 1) (announced = 1) (closed = 1) (previous = 1) (timely = 1))
      (announcement atis announced closed previous timely) := by
  unfold announcement Announcement
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem lesser_exact (simultaneous known noLoss lighter : UInt64) :
    Assessment.Reply (simultaneous ≤ 1 ∧ known ≤ 1 ∧ noLoss ≤ 1 ∧ lighter ≤ 1)
      (Lesser (simultaneous = 1) (known = 1) (noLoss = 1) (lighter = 1))
      (lesser simultaneous known noLoss lighter) := by
  unfold lesser Lesser
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem traffic_exact (directed first second ackFirst ackSecond time byClearance : UInt64) :
    Assessment.Reply (directed ≤ 1 ∧ first ≤ 1 ∧ second ≤ 1 ∧ ackFirst ≤ 1 ∧ ackSecond ≤ 1 ∧ time ≤ 1 ∧
        byClearance ≤ 1)
      (Traffic (directed = 1) (first = 1) (second = 1) (ackFirst = 1) (ackSecond = 1) (time = 1)
        (byClearance = 1))
      (traffic directed first second ackFirst ackSecond time byClearance) := by
  unfold traffic Traffic
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem crossing_exact (cross beyond informed acknowledged : UInt64) :
    Assessment.Reply (cross ≤ 1 ∧ beyond ≤ 1 ∧ informed ≤ 1 ∧ acknowledged ≤ 1)
      (Crossing (cross = 1) (beyond = 1) (informed = 1) (acknowledged = 1))
      (crossing cross beyond informed acknowledged) := by
  unfold crossing Crossing
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Lahso
