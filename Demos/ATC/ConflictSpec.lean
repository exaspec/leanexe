module

public import Demos.ATC.VortexSpec

@[expose] public section

/-! Predicted conflict on one physical runway.

An aircraft approaches a line it must not pass until another mover is clear of the runway.
Times count from the measurement of the aircraft's position.  The caller supplies bounds on
the remaining distance, on the speed over the whole interval, and on the time at which the
other mover is clear.  Distances use thousandths of a foot, speeds feet per second, and times
thousandths of a second.

The caller establishes that the bounds hold for the actual movements, that every pair of
movements that can conflict is in the roster, and that the readings of each transmission
include the true one. -/

namespace Demos.ATC.Conflict

structure Bounds where
  dLo : UInt64
  dHi : UInt64
  vLo : UInt64
  vHi : UInt64
  gLo : UInt64
  gHi : UInt64
  deriving Repr, DecidableEq

/-- A motion toward the line and the time at which the other mover is clear. -/
structure World (b : Bounds) (remaining : Rat → Rat) (clear : Rat) : Prop where
  start : (b.dLo.toNat : Rat) ≤ remaining 0 ∧ remaining 0 ≤ b.dHi.toNat
  speed : ∀ s t, 0 ≤ s → s ≤ t →
    b.vLo.toNat * (t - s) ≤ remaining s - remaining t ∧
      remaining s - remaining t ≤ b.vHi.toNat * (t - s)
  gap : (b.gLo.toNat : Rat) ≤ clear ∧ clear ≤ b.gHi.toNat

/-- The aircraft stays short of the line, or at it, until the other mover is clear. -/
def Separated (remaining : Rat → Rat) (clear : Rat) : Prop :=
  ∀ s, 0 ≤ s → s ≤ clear → 0 ≤ remaining s

/-- The aircraft passes the line before the other mover is clear. -/
def Conflicting (remaining : Rat → Rat) (clear : Rat) : Prop :=
  ∃ s, 0 ≤ s ∧ s ≤ clear ∧ remaining s < 0

/-- One reading of the evidence: a motion with bounds, two event windows on one clock in
which the first event (clear of the runway) must not follow the second, or two movements that
may go in either order.  For `either`, the first movement finishes in `[a₀, a₁]` and the second
starts in `[b₀, b₁]`, and the second finishes in `[c₀, c₁]` and the first starts in `[d₀, d₁]`. -/
inductive Reading where
  | motion (b : Bounds)
  | events (s₀ s₁ t₀ t₁ : UInt64)
  | either (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : UInt64)
  deriving Repr, DecidableEq

def Bounds.Fits (b : Bounds) : Prop :=
  b.dLo ≤ 4294967295 ∧ b.dHi ≤ 4294967295 ∧ b.vLo ≤ 4294967295 ∧ b.vHi ≤ 4294967295 ∧
    b.gLo ≤ 4294967295 ∧ b.gHi ≤ 4294967295

/-- Some movement fits the reading, and every movement that fits keeps the order. -/
def Reading.Safe : Reading → Prop
  | .motion b => b.Fits ∧ (∃ r c, World b r c) ∧ ∀ r c, World b r c → Separated r c
  | .events s₀ s₁ t₀ t₁ => (∃ s t, Vortex.World s₀ s₁ t₀ t₁ s t) ∧
      ∀ s t, Vortex.World s₀ s₁ t₀ t₁ s t → s ≤ t
  | .either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ =>
      (∃ x y z w, Vortex.World a₀ a₁ b₀ b₁ x y ∧ Vortex.World c₀ c₁ d₀ d₁ z w) ∧
      ∀ x y z w, Vortex.World a₀ a₁ b₀ b₁ x y → Vortex.World c₀ c₁ d₀ d₁ z w → x ≤ y ∨ z ≤ w

/-- Some movement fits the reading, and every movement that fits breaks the order, or for
`either`, both orders. -/
def Reading.Unsafe : Reading → Prop
  | .motion b => b.Fits ∧ (∃ r c, World b r c) ∧ ∀ r c, World b r c → Conflicting r c
  | .events s₀ s₁ t₀ t₁ => (∃ s t, Vortex.World s₀ s₁ t₀ t₁ s t) ∧
      ∀ s t, Vortex.World s₀ s₁ t₀ t₁ s t → t < s
  | .either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ =>
      (∃ x y z w, Vortex.World a₀ a₁ b₀ b₁ x y ∧ Vortex.World c₀ c₁ d₀ d₁ z w) ∧
      ∀ x y z w, Vortex.World a₀ a₁ b₀ b₁ x y → Vortex.World c₀ c₁ d₀ d₁ z w → y < x ∧ w < z

/-- Two movements on one runway, with every reading of the evidence about them. -/
structure Pair where
  id : UInt64
  readings : List Reading
  deriving Repr

def Pair.Safe (p : Pair) : Prop := p.readings ≠ [] ∧ ∀ r ∈ p.readings, r.Safe
def Pair.Unsafe (p : Pair) : Prop := p.readings ≠ [] ∧ ∀ r ∈ p.readings, r.Unsafe

end Demos.ATC.Conflict
