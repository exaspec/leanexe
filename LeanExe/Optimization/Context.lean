module

public import LeanExe.Optimization.Bodies

@[expose] public section

/-! Rules that inspect the original module. First specialize calls in
that module, then transport the resulting code across changed callees.
The form check is on the new instructions for this order of simulation. -/

namespace LeanExe.Optimization.Context

open Wasm Wasm.Encoding

def Same (m : Module) (p q : Program) := ∀ f, Sim f m m p q

variable {m : Module} {p q : Program}

theorem refl (m : Module) (p : Program) : Same m p p :=
  fun _ _ _ _ _ => .inl rfl

abbrev Rule (m : Module) := (op : Instruction) → (p : Program) →
  { q : Program // Same m (op :: p) q }

abbrev Rewrite (m : Module) := (p : Program) → {q : Program // Same m p q}

abbrev One (m : Module) := (i : Instruction) →
  { j : Instruction // ∀ fuel, SimOne fuel m m i j }

def scan (rule : Rule m) (inside : One m) : Rewrite m
  | [] => ⟨[], refl _ _⟩
  | op :: rest =>
    let a := inside op
    let b := scan rule inside rest
    let c := rule a.val b.val
    ⟨c.val, fun f _ st s env =>
      (Sim.cons (a.property f) (b.property f) st s env).trans (c.property f st s env)⟩

def descendWith (rule inLoop : Rule m) : Nat → One m
  | n+1, .block a b p pt rt =>
    let u := scan rule (descendWith rule inLoop n) p
    ⟨.block a b u.val pt rt, by
      intro f
      cases f with
      | zero => exact SimOne.zero _ _ _ _
      | succ f => exact Sim.block (u.property f) a b pt rt⟩
  | n+1, .loop a b p pt rt =>
    let u := scan inLoop (descendWith inLoop inLoop n) p
    ⟨.loop a b u.val pt rt, by
      intro f
      induction f with
      | zero => exact SimOne.zero _ _ _ _
      | succ f ih => exact Sim.loop (u.property f) a b pt rt ih⟩
  | n+1, .iff a b p q pt rt =>
    let u := scan rule (descendWith rule inLoop n) p
    let v := scan rule (descendWith rule inLoop n) q
    ⟨.iff a b u.val v.val pt rt, by
      intro f
      cases f with
      | zero => exact SimOne.zero _ _ _ _
      | succ f => exact Sim.iff (u.property f) (v.property f) a b pt rt⟩
  | _, i => ⟨i, fun _ _ _ _ _ => .inl rfl⟩

def descend (rule : Rule m) := descendWith rule rule

def inLoops (rule : Rule m) : Rewrite m :=
  let skip : Rule m := fun i p => ⟨_, refl m (i :: p)⟩
  scan skip (descendWith skip rule 64)

def walk (rule : Rule m) : Rewrite m := scan rule (descend rule 64)

def result (edit : Rewrite m) : Module :=
  Change.rewriteBodies (fun p => (edit p).val) m

theorem correct (edit : Rewrite m)
    (forms : ∀ f ∈ (result edit).funcs, checkProgramForm f.body = true) :
    Equivalent m (result edit) := by
  apply Change.correct
  intro fuel ops f hf σ st s env
  have ok := forms _ (List.mem_map_of_mem hf)
  exact ((edit f.body).property fuel st s env).trans
    (Change.program _ _ ops (checkProgramForm_sound ok) st s env)

def pass (edit : (m : Module) → Rewrite m) : Pass Equivalent where
  apply m :=
    let output := result (edit m)
    if h : ∀ f ∈ output.funcs, checkProgramForm f.body = true then
      .ok ⟨output, correct (edit m) h⟩
    else .error "unsupported rewritten Wasm instruction or block type"

end LeanExe.Optimization.Context
