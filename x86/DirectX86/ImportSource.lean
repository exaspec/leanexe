module

public import DirectX86.CallSemantics

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type}

def machineStore (m : Module) (env : HostEnv α) (st : Store α) : MachineStore α :=
  ⟨⟨#[⟨m, env, #[]⟩], ⟨0⟩⟩, st⟩

def importStart (m : Module) (env : HostEnv α) (i : Nat) (d : ImportDecl) (st : Store α)
    (args : List Value) : Source α :=
  ⟨⟨.running ⟨⟨[], [], args.reverse⟩, [.call i], d.results.length, [], [], []⟩,
    machineStore m env st⟩, [⟨0, false⟩]⟩

def importEnd (m : Module) (env : HostEnv α) (st : Store α) (out : ObservableOutcome) : Source α :=
  ⟨⟨out.toExpr, machineStore m env st⟩, [⟨0, false⟩]⟩

variable {m : Module} {im : Native.Image} {env : HostEnv α} {st t : Store α}
    {args vs : List Value} {i : Nat} {d : ImportDecl} {f : HostFn α} {budget : Nat}

theorem begin_import (imp : m.imports[i]? = some d) (host : env.funcs[i]? = some f)
    (arity : args.length = d.params.length) :
    beginCall m im env i st args (importStart m env i d st args) := by
  have bound := (List.getElem?_eq_some_iff.mp imp).1
  have len : args.reverse.length = d.params.length := by simpa
  refine ⟨?_, by simp [importStart, allocate, specialized, charge, bound]⟩
  simp only [importStart, machineStore, initConfig, bound, ↓reduceIte, imp, host, ← len,
    List.take_length, List.drop_length]

theorem import_effects (imp : m.imports[i]? = some d) (arity : args.length = d.params.length) :
    effects (importStart m env i d st args).config (.host i) = [⟨i, st, args⟩] := by
  have take : args.reverse.take d.params.length = args.reverse := by
    rw [← show args.reverse.length = d.params.length by simpa, List.take_length]
  simp [effects, importStart, machineStore, imp, take]

theorem import_return (imp : m.imports[i]? = some d) (host : env.funcs[i]? = some f)
    (arity : args.length = d.params.length) (size : vs.length = d.results.length)
    (reply : f.invoke st args = .Return vs t) :
    Prefix m im budget (importStart m env i d st args) [⟨i, st, args⟩]
      (importEnd m env t (.done vs)) := by
  obtain ⟨bound, decl⟩ := List.getElem?_eq_some_iff.mp imp
  have len : args.reverse.length = d.params.length := by simpa
  have ok : [0].sum ≤ budget := by simp
  have step := Step.callHostReturn (store := machineStore m env st) (values := args.reverse)
    (params := []) (localValues := []) (code := []) (arity := d.results.length)
    (remainder := []) (calls := []) (controls := []) (results := vs) (wasm := t)
    bound decl host (by rw [← len, List.take_length, List.reverse_reverse]; exact reply)
  have first := Move.step (m := m) (im := im) (stack := [⟨0, false⟩]) step
  have event := import_effects (env := env) (st := st) imp arity
  dsimp only [importStart] at event
  rw [event] at first
  rw [show vs.take d.results.length = vs by rw [← size, List.take_length],
    ← len, List.drop_length, List.append_nil] at first
  refine .cons (ys := []) ok first ?_
  have last := Step.finish (store := machineStore m env t) (locals := ⟨[], [], vs⟩)
    (arity := d.results.length) (remainder := [])
  rw [show vs.take d.results.length = vs by rw [← size, List.take_length], List.append_nil] at last
  exact .cons (xs := []) (ys := []) ok (.step last) (.nil ok)

theorem import_trap {msg : String} (imp : m.imports[i]? = some d) (host : env.funcs[i]? = some f)
    (arity : args.length = d.params.length) (reply : f.invoke st args = .Trap t msg) :
    Prefix m im budget (importStart m env i d st args) [⟨i, st, args⟩]
      (importEnd m env t (.trapped (.host msg))) := by
  obtain ⟨bound, decl⟩ := List.getElem?_eq_some_iff.mp imp
  have len : args.reverse.length = d.params.length := by simpa
  have ok : [0].sum ≤ budget := by simp
  have step := Step.callHostTrap (store := machineStore m env st) (values := args.reverse)
    (params := []) (localValues := []) (code := []) (arity := d.results.length)
    (remainder := []) (calls := []) (controls := []) (message := msg) (wasm := t)
    bound decl host (by rw [← len, List.take_length, List.reverse_reverse]; exact reply)
  have first := Move.step (m := m) (im := im) (stack := [⟨0, false⟩]) step
  have event := import_effects (env := env) (st := st) imp arity
  dsimp only [importStart] at event
  rw [event] at first
  exact .cons (ys := []) ok first (.nil ok)

#print axioms import_return
#print axioms import_trap

end LeanExe.X86.Execution
