module

public import LeanExe.Optimization.Bodies

@[expose] public section

namespace LeanExe.Optimization

open Wasm

/-- A rule receives the next instruction and the already rewritten suffix
in the same control frame. Every possible output needs a local proof. -/
abbrev Rule := (i : Instruction) → (tail : Program) → { q : Program // SameCode (i :: tail) q }

abbrev RewriteOp := (i : Instruction) →
  { j : Instruction // ∀ fuel m, SimOne fuel m m i j }

def scan (rule : Rule) (inside : RewriteOp) : Rewrite
  | [] => ⟨[], SameCode.refl []⟩
  | head :: rest =>
    let a := inside head
    let b := scan rule inside rest
    let c := rule a.val b.val
    ⟨c.val, SameCode.trans (fun f m => Sim.cons (a.property f m) (b.property f m)) c.property⟩

/-- Stop descent at the nesting budget. The tail of a long straight-line
sequence consumes no nesting budget. -/
def nested (visit : RewriteOp → Rewrite) : Nat → RewriteOp
  | depth + 1, .block a b p pt rt =>
    let u := visit (nested visit depth) p
    ⟨.block a b u.val pt rt, by
      intro f m
      cases f with
      | zero => exact SimOne.zero _ _ _ _
      | succ f => exact Sim.block (u.property f m) a b pt rt⟩
  | depth + 1, .loop a b p pt rt =>
    let u := visit (nested visit depth) p
    ⟨.loop a b u.val pt rt, by
      intro f m
      induction f with
      | zero => exact SimOne.zero _ _ _ _
      | succ f ih => exact Sim.loop (u.property f m) a b pt rt ih⟩
  | depth + 1, .iff a b p q pt rt =>
    let u := visit (nested visit depth) p
    let v := visit (nested visit depth) q
    ⟨.iff a b u.val v.val pt rt, by
      intro f m
      cases f with
      | zero => exact SimOne.zero _ _ _ _
      | succ f => exact Sim.iff (u.property f m) (v.property f m) a b pt rt⟩
  | _, i => ⟨i, by intro f m σ st s env; exact .inl rfl⟩

def descend (rule : Rule) := nested (scan rule)

def walk (rule : Rule) (depth : Nat := 64) : Rewrite :=
  scan rule (descend rule depth)

/-- Combine certified traversals and check the input domain once. -/
def Rewrite.thenDo (first second : Rewrite) : Rewrite := fun p =>
  let a := first p
  let b := second a.val
  ⟨b.val, SameCode.trans a.property b.property⟩

end LeanExe.Optimization
