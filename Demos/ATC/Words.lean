module

public import Demos.ATC.Wake
public import Demos.ATC.Refinement

@[expose] public section

/-! Fixed-size entry functions. The adapter supplies validated identities,
configuration comparisons and time windows rounded outward to whole seconds.
The theorems relate these inputs to the typed Lean reference. -/

namespace Demos.ATC.Words

/-- A positive answer includes the profile and evidence guards. -/
def crossingMet (valid gap same conditional approved passed due issued reserved : Bool) : Bool :=
  valid && !gap && same && !conditional && approved && passed && !due && !issued && !reserved

theorem crossingMet_iff {p : Plan} {h : History} {s : State}
    (rep : Represents p h s) (a : Airport) (c : Crossing) (cond : Bool) :
    crossingMet (decide (p.Valid a)) s.gap (decide (c = p.crossing)) cond
      s.approved s.passed s.readbackDue s.issued s.reserved ↔
    Policy.Allows a p h (.cross c cond) := by
  rw [← check_iff rep]
  simp [crossingMet, check, accept_ite, checkCross_iff]
  grind

/-- Zero is an unsupported pair and cannot grant a positive result. -/
def wakeSeconds (lead following : WakeClass) : UInt64 :=
  if following == .A then 0
  else if lead == .A then 180
  else if lead == .B || lead == .D then 120
  else if lead == .C then
    if following == .B || following == .C || following == .D then 0 else 120
  else if lead == .E && following == .I then 120
  else 0

theorem wakeSeconds_eq (l f : WakeClass) :
    (wakeSeconds l f).toNat = (Wake.interval l f).getD 0 := by
  cases l <;> cases f <;> decide +kernel

/-- Check order before subtracting. Adding the minimum to the latest
start could overflow even when every input is a valid word. -/
def wakeMet (sameRunway distinctOps distinctAircraft full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) : Bool :=
  if sameRunway && distinctOps && distinctAircraft && full && timeMethod &&
      startLo ≤ startHi && startHi ≤ nowLo && nowLo ≤ nowHi then
    let n := wakeSeconds lead following
    n != 0 && n ≤ nowLo - startHi
  else false

def pair (leader follower : Departure) (full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) : Wake.Pair :=
  ⟨leader, follower, lead, following, full, timeMethod,
    ⟨startLo.toNat, startHi.toNat⟩, ⟨nowLo.toNat, nowHi.toNat⟩⟩

theorem interval_nonzero {lead following : WakeClass} {n : Nat}
    (e : Wake.interval lead following = some n) : n ≠ 0 := by
  have h := (Wake.interval_iff _ _ _).mp e
  unfold FAA.WakeInterval at h
  grind

/-- Equivalence includes out-of-order clocks, unknown pairs and the entire
UInt64 range. A negative result can mean hold or refer. -/
theorem wakeMet_iff (leader follower : Departure) (full timeMethod : Bool)
    (lead following : WakeClass) (startLo startHi nowLo nowHi : UInt64) :
    wakeMet (decide (leader.runway = follower.runway))
      (decide (leader.operation ≠ follower.operation))
      (decide (leader.aircraft ≠ follower.aircraft))
      full timeMethod lead following startLo startHi nowLo nowHi ↔
    Wake.assess (pair leader follower full timeMethod lead following startLo startHi nowLo nowHi)
      = .intervalMet := by
  unfold wakeMet Wake.assess
  simp only [pair, Wake.Pair.Valid, Rat.natCast_le_natCast, Bool.and_eq_true,
    decide_eq_true_eq, UInt64.le_iff_toNat_le]
  split
  · rename_i ok
    have hle : startHi ≤ nowLo := by rw [UInt64.le_iff_toNat_le]; exact ok.1.2
    rw [ite_eq_left (by grind)]
    cases e : Wake.interval lead following with
    | none =>
      have hz : wakeSeconds lead following = 0 := by
        have eq := wakeSeconds_eq lead following
        rw [e] at eq
        change (wakeSeconds lead following).toNat = 0 at eq
        exact UInt64.toNat_inj.mp eq
      simp [hz]
    | some n =>
      have ne := interval_nonzero e
      have eq := wakeSeconds_eq lead following
      rw [e] at eq
      change (wakeSeconds lead following).toNat = n at eq
      have nz : wakeSeconds lead following ≠ 0 := by
        intro zero
        rw [zero, UInt64.toNat_zero] at eq
        exact ne eq.symm
      simp [nz, UInt64.toNat_sub_of_le _ _ hle, eq,
        ← Rat.natCast_add, Rat.natCast_le_natCast]
      omega
  · rw [ite_eq_right (by grind)]
    simp

end Demos.ATC.Words
