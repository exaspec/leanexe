module

public import DirectX86.Lower
public import Interpreter.Wasm.Semantics

@[expose] public section

/-! Each accepted step represents the exact operand stack of Talos.
The store and all the original local slots stay unchanged. -/

namespace LeanExe.X86

open Wasm

variable {n : Nat} {α : Type} (args : Fin n → UInt64) (fuel : Nat)
  (m : Module) (st : Store α) (env : HostEnv α) (locals : List Value)

def params : List Value := List.ofFn fun i => .i64 (args i)

def frame (stack : List (Term n)) : Locals :=
  ⟨params args, locals, stack.map fun e => .i64 (e.eval args)⟩

theorem step_exec {stack next : List (Term n)} {i : Instruction}
    (h : step stack i = some next) :
    execOne (fuel + 1) m st (frame args locals stack) i env =
      .Fallthrough st (frame args locals next) := by
  unfold step at h
  split at h
  · split at h
    · rename_i hi
      cases h
      simp [execOne.eq_def, frame, Locals.get, params, hi, Term.eval]
    · contradiction
  · cases h
    simp only [execOne.eq_def, frame, List.map_cons, Term.eval]
  · split at h <;> cases h
    simp only [execOne.eq_def, frame, List.map_cons, Term.eval]
  · split at h <;> cases h
    simp only [execOne.eq_def, frame, List.map_cons, Term.eval]
  · split at h <;> cases h
    simp only [execOne.eq_def, frame, List.map_cons, Term.eval]
  · contradiction

theorem lowerBody_exec {code : Program} {stack : List (Term n)} {e : Term n}
    (h : lowerBody code stack = some e) :
    exec (fuel + 1) m st (frame args locals stack) code env =
      .Fallthrough st (frame args locals [e]) := by
  induction code generalizing stack with
  | nil =>
    match stack with
    | [v] =>
      have hv : some v = some e := h
      cases hv
      simp only [exec]
    | [] | _ :: _ :: _ => exact nomatch (show none = some e from h)
  | cons i rest ih =>
    rw [lowerBody, Option.bind_eq_some_iff] at h
    obtain ⟨next, hs, hr⟩ := h
    simpa only [exec, step_exec args fuel m st env locals hs] using ih hr

/-- Talos receives the caller's stack top first and puts parameter 0 first
in the callee frame. Every positive fuel suffices for a body without calls. -/
theorem lower_run {index : Nat} {e : Term n} (h : lower m index n = some e) :
    Wasm.run (fuel + 1) m index st (params args).reverse env =
      .Success [.i64 (e.eval args)] st := by
  unfold lower at h
  split at h <;> try contradiction
  rename_i hi
  have empty : m.imports = [] := List.isEmpty_iff.mp hi
  split at h <;> try contradiction
  rename_i f hf
  split at h <;> try contradiction
  rename_i sig
  obtain ⟨hp, hr⟩ := sig
  have len : f.numParams = (params args).reverse.length := by
    simp [Function.numParams, hp, params]
  have he := lowerBody_exec args fuel m st env (f.locals.map ValueType.zero) h
  change exec (fuel + 1) m st (f.toLocals (params args)) f.body env = _ at he
  simp only [Wasm.run, empty, List.getElem?_nil, List.length_nil, Nat.sub_zero, hf, len,
    List.take_length, List.reverse_reverse, he, frame, List.map_cons, List.map_nil, hr,
    List.length_cons, List.drop_length, List.append_nil, List.take_succ_cons, List.take_zero]

#print axioms lower_run

end LeanExe.X86
