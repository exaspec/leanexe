module

public import LeanExe.Optimization.Pass
public import LeanExe.Optimization.Simulation
public import LeanExe.Encoding.FormCheck

@[expose] public section

/-! Lift any certified local rewrite to all the functions in a module.
The caller may itself have been rewritten. The induction hypothesis at
smaller fuel covers direct calls, including recursion. -/

namespace LeanExe.Optimization

open Wasm Wasm.Encoding

abbrev Rewrite := (p : Program) → { q : Program // SameCode p q }

def rewriteFunction (opt : Rewrite) (f : Wasm.Function) : Wasm.Function :=
  { f with body := (opt f.body).val }

def rewriteBodies (opt : Rewrite) (m : Module) : Module :=
  { m with funcs := m.funcs.map (rewriteFunction opt) }

/-- Keep the complete interface, function signatures and frame layouts
and compare every function, even if the module does not export it. -/
structure Equivalent (m n : Module) : Prop where
  metadata : { n with funcs := m.funcs } = m
  frames : n.funcs.map (fun f => { f with body := [] }) = m.funcs.map (fun f => { f with body := [] })
  runs : ∀ {σ : Type} (fuel id : Nat) (st : Store σ) (args : List Value) (env : HostEnv σ),
    ResultEq (run fuel m id st args env) (run fuel n id st args env)

namespace Rewrite

variable (opt : Rewrite) (m : Module)

def Calls (fuel : Nat) : Prop :=
  ∀ {σ : Type} (id : Nat) (st : Store σ) (args : List Value) (env : HostEnv σ),
    ResultEq (run fuel m id st args env) (run fuel (rewriteBodies opt m) id st args env)

def Ops (fuel : Nat) : Prop :=
  ∀ {i : Instruction}, InstructionForm i → SimOne fuel m (rewriteBodies opt m) i i

theorem program {fuel : Nat} (one : Ops opt m fuel) {p : Program} (form : ProgramForm p) :
    Sim fuel m (rewriteBodies opt m) p p := by
  induction p with
  | nil =>
    intro σ st s env
    simp only [exec]
    exact .inl rfl
  | cons i tail ih =>
    cases form with
    | cons _ _ first rest => exact Sim.cons (one first) (ih rest)

theorem step {fuel : Nat} (one : Ops opt m fuel) (calls : Calls opt m fuel) :
    Ops opt m (fuel + 1) := by
  intro i form
  cases form with
  | block _ _ _ body => exact Sim.block (program opt m one body) _ _ _ _
  | loop types body ty form =>
    exact Sim.loop (program opt m one form) _ _ _ _ (one (.loop types body ty form))
  | iff _ _ _ _ yes no => exact Sim.iff (program opt m one yes) (program opt m one no) _ _ _ _
  | call id _ =>
    intro σ st s env
    simp only [execOne.eq_def]
    rcases calls id st s.values env with eq | ⟨x, y, e, e'⟩
    · rw [eq]; exact .inl rfl
    · rw [e, e']; exact .inr ⟨x, y, rfl, rfl⟩
  | _ =>
    intro σ st s env
    apply Or.inl
    simp only [execOne.eq_def, rewriteBodies] <;> rfl

theorem entries (forms : ∀ f ∈ m.funcs, ProgramForm f.body) (fuel : Nat)
    (one : Ops opt m fuel)
    (tail : ∀ {σ : Type} (id : Nat) (st : Store σ) (vs : List Value) (env : HostEnv σ),
      ResultEq (runTail fuel m id st vs env)
        (runTail fuel (rewriteBodies opt m) id st vs env)) :
    Calls opt m fuel := by
  intro σ id st args env
  simp only [run, rewriteBodies, List.getElem?_map]
  cases m.imports[id]? with
  | some imp => exact .inl rfl
  | none =>
    cases hf : m.funcs[id - m.imports.length]? with
    | none => exact .inl rfl
    | some f =>
      let s := f.toLocals (args.take f.numParams).reverse
      have same := (program opt m one (forms f (List.mem_of_getElem? hf)) st s env).trans
        ((opt f.body).property fuel (rewriteBodies opt m) st s env)
      simp only [Option.map, rewriteFunction, Wasm.Function.toLocals, Wasm.Function.numParams]
      simp only [s, Wasm.Function.toLocals, Wasm.Function.numParams, rewriteBodies] at same
      rcases same with eq | ⟨x, y, e, e'⟩
      · rw [← eq]
        cases exec fuel m st { params := (args.take f.params.length).reverse, locals := f.locals.map ValueType.zero } f.body env with
        | ReturnCall k state vs =>
          simp only
          have ht := tail k state vs env
          unfold rewriteBodies at ht
          rcases ht with e | ⟨x, y, e, e'⟩
          · rw [e]; exact .inl rfl
          · rw [e, e']; exact .inr ⟨x, y, rfl, rfl⟩
        | Break k _ _ => cases k <;> exact .inl rfl
        | _ => exact .inl rfl
      · rw [e, e']; exact .inr ⟨x, y, rfl, rfl⟩

theorem correct (forms : ∀ f ∈ m.funcs, ProgramForm f.body) :
    Equivalent m (rewriteBodies opt m) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [rewriteBodies, List.map_map, Function.comp_def, rewriteFunction]
  · have both : ∀ fuel, Ops opt m fuel ∧ Calls opt m fuel := by
      intro fuel
      induction fuel with
      | zero =>
        have one : Ops opt m 0 := fun {_} _ => SimOne.zero _ _ _ _
        refine ⟨one, entries opt m forms 0 one ?_⟩
        intros
        simp only [runTail]
        exact .inl rfl
      | succ f ih =>
        have one : Ops opt m (f + 1) := step opt m ih.1 ih.2
        refine ⟨one, entries opt m forms _ one ?_⟩
        intro σ id st vs env
        simp only [runTail]
        exact ih.2 id st vs env
    exact fun {_} fuel => (both fuel).2

end Rewrite

def bodyPass (opt : Rewrite) : Pass Equivalent where
  apply m :=
    if ok : ∀ f ∈ m.funcs, checkProgramForm f.body = true then
      .ok ⟨rewriteBodies opt m, Rewrite.correct opt m
        (fun f hf => checkProgramForm_sound (ok f hf))⟩
    else .error "unsupported Wasm instruction or block type"

end LeanExe.Optimization
