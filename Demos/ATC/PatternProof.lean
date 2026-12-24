module

public import Demos.ATC.Pattern

@[expose] public section

namespace Demos.ATC.Pattern

theorem phase_exact (kind prior observation : UInt64) :
    Assessment.Reply (1 ≤ kind ∧ kind ≤ 3 ∧ prior ≤ 1 ∧ observation ≤ 3)
      (Phase kind.toNat (prior = 1) observation.toNat)
      (phase kind prior observation) := by
  unfold phase Phase
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem sequenceRule_exact (needed adjusted hold readback : UInt64) :
    Assessment.Reply (needed ≤ 1 ∧ adjusted ≤ 1 ∧ hold ≤ 1 ∧ readback ≤ 1)
      (SequenceRule (needed = 1) (adjusted = 1) (hold = 1) (readback = 1))
      (sequenceRule needed adjusted hold readback) := by
  unfold sequenceRule SequenceRule
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem optionUse_exact (tower approved : UInt64) :
    Assessment.Reply (tower ≤ 1 ∧ approved ≤ 1)
      (OptionUse (tower = 1) (approved = 1))
      (optionUse tower approved) := by
  unfold optionUse OptionUse
  apply Assessment.evaluate
  intro hv
  rfl

theorem weather_exact (same vfr visual : UInt64) :
    Assessment.Reply (same ≤ 1 ∧ vfr ≤ 1 ∧ visual ≤ 1)
      (Weather (same = 1) (vfr = 1) (visual = 1))
      (weather same vfr visual) := by
  unfold weather Weather
  apply Assessment.evaluate
  intro hv
  rfl

theorem communication_exact (radioA radioB trafficA trafficB : UInt64) :
    Assessment.Reply (radioA ≤ 1 ∧ radioB ≤ 1 ∧ trafficA ≤ 1 ∧ trafficB ≤ 1)
      (Communication (radioA = 1) (radioB = 1) (trafficA = 1) (trafficB = 1))
      (communication radioA radioB trafficA trafficB) := by
  unfold communication Communication
  apply Assessment.evaluate
  intro hv
  rfl

theorem sameDirection_exact (heavy third strip feet : UInt64) :
    Assessment.Reply (heavy ≤ 1 ∧ third ≤ 1 ∧ strip ≤ 1)
      (SameDirection (heavy = 1) (third = 1) (strip = 1) feet.toNat)
      (sameDirection heavy third strip feet) := by
  unfold sameDirection SameDirection
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem opposite_exact (night strip feet : UInt64) :
    Assessment.Reply (night ≤ 1 ∧ strip ≤ 1)
      (Opposite (night = 1) (strip = 1) feet.toNat)
      (opposite night strip feet) := by
  unfold opposite Opposite
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem restricted_exact (height holding departing personnel warned traffic advised : UInt64) :
    Assessment.Reply (holding ≤ 1 ∧ departing ≤ 1 ∧ personnel ≤ 1 ∧ warned ≤ 1 ∧ traffic ≤ 1 ∧ advised ≤
        1)
      (Restricted height.toNat (holding = 1) (departing = 1) (personnel = 1) (warned = 1) (traffic = 1)
        (advised = 1))
      (restricted height holding departing personnel warned traffic advised) := by
  unfold restricted Restricted
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem closedTraffic_exact (answered approved compatible : UInt64) :
    Assessment.Reply (answered ≤ 1 ∧ approved ≤ 1 ∧ compatible ≤ 1)
      (ClosedTraffic (answered = 1) (approved = 1) (compatible = 1))
      (closedTraffic answered approved compatible) := by
  unfold closedTraffic ClosedTraffic
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem overhead_exact (standardAltitude standardDirection familiar altitude direction initialReport :
        UInt64) :
    Assessment.Reply (standardAltitude ≤ 1 ∧ standardDirection ≤ 1 ∧ familiar ≤ 1 ∧ altitude ≤ 1 ∧
        direction ≤ 1 ∧ initialReport ≤ 1)
      (Overhead (standardAltitude = 1) (standardDirection = 1) (familiar = 1) (altitude = 1) (direction =
        1) (initialReport = 1))
      (overhead standardAltitude standardDirection familiar altitude direction initialReport) := by
  unfold overhead Overhead
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem overheadBreak_exact (standard stated reportRequired requested pathConflict timely : UInt64) :
    Assessment.Reply (standard ≤ 1 ∧ stated ≤ 1 ∧ reportRequired ≤ 1 ∧ requested ≤ 1 ∧ pathConflict ≤ 1 ∧
        timely ≤ 1)
      (OverheadBreak (standard = 1) (stated = 1) (reportRequired = 1) (requested = 1) (pathConflict = 1)
        (timely = 1))
      (overheadBreak standard stated reportRequired requested pathConflict timely) := by
  unfold overheadBreak OverheadBreak
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem overheadFlight_exact (ifrPlan cancelledAtInitial vfr : UInt64) :
    Assessment.Reply (ifrPlan ≤ 1 ∧ cancelledAtInitial ≤ 1 ∧ vfr ≤ 1)
      (OverheadFlight (ifrPlan = 1) (cancelledAtInitial = 1) (vfr = 1))
      (overheadFlight ifrPlan cancelledAtInitial vfr) := by
  unfold overheadFlight OverheadFlight
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem practice_exact (eligible procedure steps termination exchange traffic altitudeBefore : UInt64) :
    Assessment.Reply (eligible ≤ 1 ∧ procedure ≤ 1 ∧ steps ≤ 1 ∧ termination ≤ 1 ∧ exchange ≤ 1 ∧ traffic
        ≤ 1 ∧ altitudeBefore ≤ 1)
      (Practice (eligible = 1) (procedure = 1) (steps = 1) (termination = 1) (exchange = 1) (traffic = 1)
        (altitudeBefore = 1))
      (practice eligible procedure steps termination exchange traffic altitudeBefore) := by
  unfold practice Practice
  apply Assessment.evaluate
  intro hv
  rfl

theorem reports_exact (overheadMode entry lowKey position appropriate instruction : UInt64) :
    Assessment.Reply (overheadMode ≤ 1 ∧ entry ≤ 1 ∧ lowKey ≤ 1 ∧ position ≤ 1 ∧ appropriate ≤ 1 ∧
        instruction ≤ 1)
      (Reports (overheadMode = 1) (entry = 1) (lowKey = 1) (position = 1) (appropriate = 1) (instruction
        = 1))
      (reports overheadMode entry lowKey position appropriate instruction) := by
  unfold reports Reports
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

def classify (kind : UInt64) : List UInt64 → UInt64
  | [] => 2
  | x :: xs => phase kind (if classify kind xs = 1 then 1 else 0) x

theorem classify_exact (kind : UInt64) (observations : List UInt64)
    (lo : 1 ≤ kind) (hi : kind ≤ 3) (valid : ∀ x ∈ observations, x ≤ 3) :
    classify kind observations = 1 ↔ Departing kind observations := by
  induction observations with
  | nil => simp [classify, Departing]
  | cons x xs ih =>
    have h := valid x (by simp)
    have eq : Departing kind (x :: xs) ↔ kind = x ∨ Departing kind xs := by
      simp [Departing]
    rw [eq, ← ih (fun y hy => valid y (by simp [hy]))]
    by_cases prev : classify kind xs = 1 <;> simp [classify, phase, prev, h, lo, hi]

end Demos.ATC.Pattern
