module

public import Demos.ATC.Assessment

@[expose] public section

namespace Demos.ATC.Chronology

/-! Each event has its own closed interval of possible times.  A list proposes a serial
order.  Two events with the same time may occur in either order unless the host has independent
evidence fixing their order.  No independence of the events' effects is assumed.  The time model
requires that every assignment in the product of the intervals is possible before ordering. -/

structure Window where
  lo : UInt64
  hi : UInt64

def Realized (bound : Nat) : List Window → Prop
  | [] => True
  | x :: xs => ∃ t : Nat, bound ≤ t ∧ x.lo.toNat ≤ t ∧ t ≤ x.hi.toNat ∧ Realized t xs

/-- One earlier lower bound and one later upper bound.  Strict mode requires distinct clock ticks. -/
def Possible (earlier later : Nat) (strict : Prop) : Prop :=
  ∃ x y : Nat, earlier ≤ x ∧ y ≤ later ∧ x ≤ y ∧ (strict → x < y)

/-- Feasibility of one timing window under a lower bound, with or without a strict predecessor. -/
def Assignable (floorTime lo hi : Nat) (distinct : Prop) : Prop :=
  ∃ t, lo ≤ t ∧ t ≤ hi ∧ floorTime ≤ t ∧ (distinct → floorTime < t)

end Demos.ATC.Chronology
