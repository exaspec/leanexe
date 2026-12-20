module

public import DirectX86.ControlParse

/-! Bound recursive calls by the remaining source fuel. Acyclic
clients can still use a single reservation for all invocations. -/

@[expose] public section

namespace LeanExe.X86.Native.Control

inductive Depth where
  | unlimited
  | limit (n : Nat)

def Depth.allows (d : Depth) (fuel : Nat) : Prop :=
  match d with
  | .unlimited => True
  | .limit n => fuel ≤ n

def Depth.child : Depth → Depth
  | .unlimited => .unlimited
  | .limit n => .limit (n-1)

def Depth.live (d : Depth) : Prop := d ≠ .limit 0

theorem Depth.down {d : Depth} {f g : Nat} (ok : d.allows f) (le : g ≤ f) : d.allows g := by
  cases d with
  | unlimited => trivial
  | limit n => exact le.trans ok

theorem Depth.descend {d : Depth} {f : Nat} (ok : d.allows (f+1)) :
    d.live ∧ d.child.allows f := by
  cases d with
  | unlimited => exact ⟨(by intro h; cases h), trivial⟩
  | limit n =>
    simp only [allows, child, live, ne_eq, limit.injEq] at ok ⊢
    omega

end LeanExe.X86.Native.Control
