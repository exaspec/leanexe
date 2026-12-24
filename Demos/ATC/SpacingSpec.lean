module

public import Demos.ATC.Findings

@[expose] public section

namespace Demos.ATC.Spacing

/-- JO 7110.65BB Change 3, 3-9-6(a)(1–4).  The two numbers denote same-runway
separation categories.  Wake turbulence categories have a separate table. -/
def Minimum (leader follower feet : Nat) : Prop :=
  (follower = 1 ∧ (leader = 1 ∨ leader = 2) ∧ feet = 3000) ∨
  (follower = 2 ∧ (leader = 1 ∨ leader = 2) ∧ feet = 4500) ∨
  ((leader = 3 ∧ follower ∈ [1, 2, 3] ∨ follower = 3 ∧ leader ∈ [1, 2, 3]) ∧ feet = 6000)

structure Same where
  leader : Nat
  follower : Nat
  lower : Nat
  arrival : Prop
  airborne : Prop
  beyondEnd : Prop
  turned : Prop
  landmarks : Prop
  rotor : Prop
  visual : Prop
  clear : Prop

/-- 3-9-6(a,b), at the start of the following departure roll.  For the
distance alternative the actual distance can be any number of feet no
less than the reported lower bound.  Visual means that authorized visual
separation applies to the pair.  Rotor identifies a following helicopter
or powered-lift aircraft. -/
def Same.Separated (x : Same) : Prop :=
  (x.arrival ∧ x.clear) ∨
  (¬x.arrival ∧ x.airborne ∧
    (x.beyondEnd ∨ x.turned ∨
      (x.landmarks ∧ ∃ m, Minimum x.leader x.follower m ∧
        ∀ d : Nat, x.lower ≤ d → m ≤ d) ∨ x.rotor ∧ x.visual))

structure Paths where
  arrival : Prop
  departed : Prop
  past : Prop
  turning : Prop
  clear : Prop
  rollComplete : Prop
  holdAck : Prop
  exitAck : Prop
  exiting : Prop
  lahso : Prop
  willHold : Prop
  crossed : Prop

/-- 3-9-8(b)(1–3).  Hold and exit instructions refer to the intersection.
The last alternative requires an applicable, authorized and acknowledged
land-and-hold-short clearance under JO 7110.118. -/
def Paths.Intersecting (p : Paths) : Prop :=
  (¬p.arrival ∧ p.departed ∧ (p.past ∨ p.turning)) ∨
  (p.arrival ∧ (p.clear ∨ (p.rollComplete ∧ (p.holdAck ∨ p.exitAck ∨ p.exiting)) ∨
    p.past ∨ p.lahso))

/-- 3-9-9(a).  Here passage and holding refer to the projected intersection,
and crossing refers to the departure runway. -/
def Paths.Converging (p : Paths) : Prop :=
  (¬p.arrival ∧ ((p.departed ∧ p.crossed) ∨ p.turning)) ∨
  (p.arrival ∧ ((p.rollComplete ∧ p.willHold) ∨ p.past ∨ p.crossed))

/-- 3-9-9(b).  Distances from departure ends to the centerline intersection
are in thousandths of a nautical mile.  The caller verifies the facility
directive and use of the specified aids. -/
def Near (first second : Nat) (aids : Prop) : Prop :=
  (first ≤ 1000 ∨ second ≤ 1000) ∧ ¬aids

end Demos.ATC.Spacing
