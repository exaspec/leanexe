module

public import DirectX86.Inline
public import DirectX86.Simulation
public import LeanExe.ProofKit.CallRemainder

@[expose] public section

open Wasm

namespace LeanExe.X86

variable {n k : Nat} {α : Type} (args : Fin n → UInt64) (fuel : Nat)
  (m : Module) (st : Store α) (env : HostEnv α) (locals : List Value)

theorem callArgs_values (stack : List (Term n)) (h : k ≤ stack.length) :
    (params (fun i => (callArgs stack h i).eval args)).reverse =
      (stack.take k).map (fun t => Value.i64 (t.eval args)) := by
  apply List.ext_getElem
  · simp [params, Nat.min_eq_left h]
  · intro i hi _
    have hi' : i < k := by simpa [params] using hi
    have eq : k - 1 - (k - 1 - i) = i := by omega
    simp [params, List.getElem_reverse, callArgs, eq]

theorem inlineCall_exec {stack next : List (Term n)} {index : Nat} (empty : m.imports = [])
    (h : inlineCall m index stack = some next) :
    execOne (fuel+2) m st (frame args locals stack) (.call index) env =
      .Fallthrough st (frame args locals next) := by
  unfold inlineCall at h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i len
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have run := lower_run (fun i => (callArgs stack len i).eval args) fuel m st env ht
  have full := Wasm.run_append_of_success (f := f) (by simp [empty])
    (by simpa [empty] using hf) (by simp [params]) run
    ((stack.drop f.numParams).map fun e => .i64 (e.eval args))
  rw [callArgs_values, ← List.map_append, List.take_append_drop] at full
  simp only [execOne.eq_def, frame, full, List.singleton_append, List.map_cons, Term.eval_substitute]

theorem inlineBody_exec {code : Program} {stack next : List (Term n)} (empty : m.imports = [])
    (h : code.foldlM (inlineStep m) stack = some next) :
    exec (fuel+2) m st (frame args locals stack) code env =
      .Fallthrough st (frame args locals next) := by
  induction code generalizing stack with
  | nil =>
    change some stack = some next at h
    cases h
    simp only [exec]
  | cons i rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid, hs, hr⟩ := Option.bind_eq_some_iff.mp h
    have stepOk : execOne (fuel+2) m st (frame args locals stack) i env =
        .Fallthrough st (frame args locals mid) := by
      unfold inlineStep at hs
      split at hs
      · exact inlineCall_exec args fuel m st env locals empty hs
      · exact step_exec args (fuel+1) m st env locals hs
    simpa only [exec, stepOk] using ih hr

theorem lowerCalls_run {index : Nat} {t : Term n} (h : lowerCalls m index n = some t) :
    Wasm.run (fuel+2) m index st (params args).reverse env = .Success [.i64 (t.eval args)] st := by
  unfold lowerCalls at h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i sig
  obtain ⟨empty, hp, hr⟩ := sig
  obtain ⟨out, ho, h⟩ := Option.bind_eq_some_iff.mp h
  have outEq : out = [t] := by
    cases out with
    | nil => contradiction
    | cons x rest => cases rest <;> cases h; rfl
  subst out
  have len : f.numParams = (params args).reverse.length := by
    simp [Function.numParams, hp, params]
  have he := inlineBody_exec args fuel m st env (f.locals.map ValueType.zero) empty ho
  change exec _ m st (f.toLocals (params args)) f.body env = _ at he
  simp only [Wasm.run, empty, List.getElem?_nil, List.length_nil, Nat.sub_zero, hf, len,
    List.take_length, List.reverse_reverse, he, frame, List.map_cons, List.map_nil, hr,
    List.length_cons, List.drop_length, List.append_nil, List.take_succ_cons, List.take_zero]

#print axioms lowerCalls_run

end LeanExe.X86
