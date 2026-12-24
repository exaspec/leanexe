module

public import Demos.ATC.Service

@[expose] public section

namespace Demos.ATC.Service

theorem avoid_exact (prior area affected : UInt64) :
    Assessment.Reply (prior ≤ 1)
      (Avoid (prior = 1) area.toNat affected.toNat)
      (avoid prior area affected) := by
  unfold avoid Avoid
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem emergency_exact (onAirport routeNeeded protectedArea : UInt64) :
    Assessment.Reply (onAirport ≤ 1 ∧ routeNeeded ≤ 1 ∧ protectedArea ≤ 1)
      (Emergency (onAirport = 1) (routeNeeded = 1) (protectedArea = 1))
      (emergency onAirport routeNeeded protectedArea) := by
  unfold emergency Emergency
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem monitoring_exact (permitted observed : UInt64) :
    Assessment.Reply (permitted ≤ 1 ∧ observed ≤ 1)
      (Monitoring (permitted = 1) (observed = 1))
      (monitoring permitted observed) := by
  unfold monitoring Monitoring
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem assist_exact (needed available provided : UInt64) :
    Assessment.Reply (needed ≤ 1 ∧ available ≤ 1 ∧ provided ≤ 1)
      (Assist (needed = 1) (available = 1) (provided = 1))
      (assist needed available provided) := by
  unfold assist Assist
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem basis_exact (trafficKnown airportKnown : UInt64) :
    Assessment.Reply (trafficKnown ≤ 1 ∧ airportKnown ≤ 1)
      (Basis (trafficKnown = 1) (airportKnown = 1))
      (basis trafficKnown airportKnown) := by
  unfold basis Basis
  apply Assessment.evaluate
  intro hv
  rfl

theorem preventive_exact (agreement intervened corrective : UInt64) :
    Assessment.Reply (agreement ≤ 1 ∧ intervened ≤ 1 ∧ corrective ≤ 1)
      (Preventive (agreement = 1) (intervened = 1) (corrective = 1))
      (preventive agreement intervened corrective) := by
  unfold preventive Preventive
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem traffic_exact (groundObject recognizable clearPosition radarFormat displayUsed : UInt64) :
    Assessment.Reply (groundObject ≤ 1 ∧ recognizable ≤ 1 ∧ clearPosition ≤ 1 ∧ radarFormat ≤ 1 ∧
        displayUsed ≤ 1)
      (Traffic (groundObject = 1) (recognizable = 1) (clearPosition = 1) (radarFormat = 1) (displayUsed =
        1))
      (traffic groundObject recognizable clearPosition radarFormat displayUsed) := by
  unfold traffic Traffic
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem abnormal_exact (observed requested necessary informed : UInt64) :
    Assessment.Reply (observed ≤ 1 ∧ requested ≤ 1 ∧ necessary ≤ 1 ∧ informed ≤ 1)
      (Abnormal (observed = 1) (requested = 1) (necessary = 1) (informed = 1))
      (abnormal observed requested necessary informed) := by
  unfold abnormal Abnormal
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem speed_exact (trafficPermits knots higherMinimum approved : UInt64) :
    Assessment.Reply (trafficPermits ≤ 1 ∧ higherMinimum ≤ 1 ∧ approved ≤ 1)
      (Speed (trafficPermits = 1) knots.toNat (higherMinimum = 1) (approved = 1))
      (speed trafficPermits knots higherMinimum approved) := by
  unfold speed Speed
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem maneuver_exact (essential pilotRequest aerobatic agreement noHarm noReduction : UInt64) :
    Assessment.Reply (essential ≤ 1 ∧ pilotRequest ≤ 1 ∧ aerobatic ≤ 1 ∧ agreement ≤ 1 ∧ noHarm ≤ 1 ∧
        noReduction ≤ 1)
      (Maneuver (essential = 1) (pilotRequest = 1) (aerobatic = 1) (agreement = 1) (noHarm = 1)
        (noReduction = 1))
      (maneuver essential pilotRequest aerobatic agreement noHarm noReduction) := by
  unfold maneuver Maneuver
  apply Assessment.evaluate
  intro hv
  rfl

theorem crossing_exact (trafficPermits approved : UInt64) :
    Assessment.Reply (trafficPermits ≤ 1 ∧ approved ≤ 1)
      (Crossing (trafficPermits = 1) (approved = 1))
      (crossing trafficPermits approved) := by
  unfold crossing Crossing
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem contact_exact (twoWay standby identified outside : UInt64) :
    Assessment.Reply (twoWay ≤ 1 ∧ standby ≤ 1 ∧ identified ≤ 1 ∧ outside ≤ 1)
      (Contact (twoWay = 1) (standby = 1) (identified = 1) (outside = 1))
      (contact twoWay standby identified outside) := by
  unfold contact Contact
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem outside_exact (serviceAvailable toldOutside : UInt64) :
    Assessment.Reply (serviceAvailable ≤ 1 ∧ toldOutside ≤ 1)
      (Outside (serviceAvailable = 1) (toldOutside = 1))
      (outside serviceAvailable toldOutside) := by
  unfold outside Outside
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem ash_exact (present feasible departure requiredStop rolling : UInt64) :
    Assessment.Reply (present ≤ 1 ∧ feasible ≤ 1 ∧ departure ≤ 1 ∧ requiredStop ≤ 1 ∧ rolling ≤ 1)
      (Ash (present = 1) (feasible = 1) (departure = 1) (requiredStop = 1) (rolling = 1))
      (ash present feasible departure requiredStop rolling) := by
  unfold ash Ash
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem tarmac_exact (provided firstPractical disruption unableAdvised : UInt64) :
    Assessment.Reply (provided ≤ 1 ∧ firstPractical ≤ 1 ∧ disruption ≤ 1 ∧ unableAdvised ≤ 1)
      (Tarmac (provided = 1) (firstPractical = 1) (disruption = 1) (unableAdvised = 1))
      (tarmac provided firstPractical disruption unableAdvised) := by
  unfold tarmac Tarmac
  apply Assessment.evaluate
  intro hv
  rfl

def checkEffects (x : UInt64) : List UInt64 → UInt64
  | [] => 1
  | y :: ys => avoid (if checkEffects x ys = 1 then 1 else 0) x y

def checkAreas (effects : List UInt64) : List UInt64 → UInt64
  | [] => 1
  | x :: xs => if checkAreas effects xs = 1 then checkEffects x effects else 2

theorem effects_exact (x : UInt64) (effects : List UInt64) :
    checkEffects x effects = 1 ↔ x ∉ effects := by
  induction effects with
  | nil => simp [checkEffects]
  | cons y ys ih =>
    by_cases step : checkEffects x ys = 1 <;> simp [checkEffects, avoid, ← ih, step]

theorem areas_exact (effects areas : List UInt64) :
    checkAreas effects areas = 1 ↔ DisjointAreas areas effects := by
  induction areas with
  | nil => simp [checkAreas, DisjointAreas]
  | cons x xs ih =>
    have h : DisjointAreas (x :: xs) effects ↔
        x ∉ effects ∧ DisjointAreas xs effects := by simp [DisjointAreas]
    rw [h, ← ih, checkAreas]
    split <;> simp_all [effects_exact]

end Demos.ATC.Service
