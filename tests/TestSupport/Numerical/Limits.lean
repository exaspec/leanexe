module

public import TestSupport.Numerical.Call

@[expose] public section

open Wasm LeanExe.Pipeline

namespace Performance

/-- A bound for this invocation and every postcondition established by the entry proof. -/
structure Sufficient (env : HostEnv Unit) (m : Module) (idx : Nat) (s : Store Unit)
    (args : List Value) (depth : Nat) : Prop where
  terminates : run depth m idx s args env ≠ .OutOfFuel
  preserves : ∀ {aborts post}, Runs aborts env m idx s args post → ∀ fuel ≥ depth,
    Fuel.Allowed aborts post (run fuel m idx s args env)

theorem sufficient {env : HostEnv Unit} {m : Module} {idx depth : Nat}
    {s : Store Unit} {args : List Value}
    (done : run depth m idx s args env ≠ .OutOfFuel) : Sufficient env m idx s args depth :=
  ⟨done, fun spec _ enough => Depth.budget spec done enough⟩

namespace Numerical

def Limits (norm : Nat → Nat) (linear : Nat → Nat → Nat) (m : Module) : Prop :=
  ∀ (env : HostEnv Unit) (s : Store Unit) (h : Heap), h.At s →
    ∀ (x y b k n : UInt64) (f : UInt32),
      Sufficient env m 4 s [.f32 f, .i64 n, .i64 b, .i64 y, .i64 x]
        (max (h.free.length + 6) (norm n.toNat)) ∧
      Sufficient env m 5 s [.i64 n, .i64 k, .i64 b, .i64 y, .i64 x]
        (max (h.free.length + 6) (linear k.toNat n.toNat))

def OriginalLimits := Limits (fun d => d + d + 8) (fun k n => n + k + 8)
def SharedLimits := Limits (fun d => d + 5) (fun k n => max (n + 5) ((n+1)/2 + k + 8))

def WorkspaceLimits (m : Module) : Prop :=
  ∀ (env : HostEnv Unit) (s : Store Unit) (x y b z k n : UInt64) (f : UInt32),
    Sufficient env m 2 s [.i64 z, .f32 f, .i64 k, .i64 b, .i64 y, .i64 x] (k.toNat + 5) ∧
    Sufficient env m 3 s [.i64 z, .i64 n, .i64 k, .i64 b, .i64 y, .i64 x]
      ((n.toNat+1)/2 + k.toNat + 8)

end Numerical

#print axioms sufficient

end Performance
