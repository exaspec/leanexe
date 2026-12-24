module

public import LeanExe.Optimization.Context

@[expose] public section

/-! Specialize short arithmetic helpers to an argument local at a call site.
The blocks retain the callee's control depth. Arguments remain on the stack
while two result blocks produce the divisor at the original depth. -/

namespace LeanExe.Optimization.Specialize

open Wasm

def one (p : Program) := Instruction.block 0 1 p [] [.i64]

def residue (d a : UInt64) (locals : List ValueType) (tid : Option Nat) : Wasm.Function :=
  { params := [.i64], results := [.i64], locals := .i64 :: .i64 :: locals, typeIdx := tid
    body := [.constI64 d, .localSet 2, .localGet 0, .localSet 1,
      one [.localGet 1, .localGet 2, .remUI64], .constI64 a, .mulI64] }

def divisor (d : UInt64) := one [one [.constI64 d]]

variable {m : Module} {id : Nat} {d a : UInt64} {locals : List ValueType} {tid : Option Nat}

set_option maxHeartbeats 900000 in
theorem specializeResidue (dom : m.imports[id]? = none)
    (target : m.funcs[id - m.imports.length]? = some (residue d a locals tid))
    (pos : d ≠ 0) (x : Nat) (tail : Program) :
    Context.Same m (.localGet x :: .call id :: tail)
      (.localGet x :: divisor d :: .remUI64 :: .constI64 a :: .mulI64 :: tail) := by
  intro fuel σ st s env
  apply Or.inl
  cases fuel with
  | zero => simp only [exec, execOne.eq_def]
  | succ f =>
    cases hx : s.get x with
    | none => simp only [exec, execOne.eq_def, hx]
    | some v =>
      match f with
      | 0 | 1 | _+2 =>
        simp only [exec, execOne.eq_def, hx, run_eq dom, target, divisor, residue, one,
          Wasm.Function.toLocals, Wasm.Function.numParams]
        all_goals
          simp (config := { decide := true }) [ValueType.zero,
            show 2 < 1 + (locals.length + 1 + 1) by omega,
            show 1 < 1 + (locals.length + 1 + 1) by omega]
        all_goals cases v <;> simp [pos]

def quotient (d a : UInt64) (locals : List ValueType) (tid : Option Nat) : Wasm.Function :=
  { params := [.i64, .i64], results := [.i64], locals := .i64 :: .i64 :: locals, typeIdx := tid
    body := [.localGet 0, .constI64 d, .localSet 3, .localGet 1, .localSet 2,
      one [.localGet 2, .localGet 3, .divUI64], .constI64 a, .mulI64, .addI64] }

private theorem stack (s : Locals) (vs : List Value) (i : Nat) :
    ({s with values := vs} : Locals).get i = s.get i := rfl

set_option maxHeartbeats 1200000 in
theorem specializeQuotient (dom : m.imports[id]? = none)
    (target : m.funcs[id - m.imports.length]? = some (quotient d a locals tid))
    (pos : d ≠ 0) (x y : Nat) (tail : Program) :
    Context.Same m (.localGet x :: .localGet y :: .call id :: tail)
      (.localGet x :: .localGet y :: divisor d :: .divUI64 :: .constI64 a :: .mulI64 :: .addI64 :: tail) := by
  intro fuel σ st s env
  apply Or.inl
  cases fuel with
  | zero => simp only [exec, execOne.eq_def]
  | succ f =>
    cases hx : s.get x with
    | none => simp only [exec, execOne.eq_def, hx]
    | some vx =>
      cases hy : s.get y with
      | none => simp only [exec, execOne.eq_def, hx, stack, hy]
      | some vy =>
        match f with
        | 0 | 1 | _+2 =>
          simp only [exec, execOne.eq_def, hx, stack, hy, run_eq dom, target, divisor, quotient,
            one, Wasm.Function.toLocals, Wasm.Function.numParams]
          all_goals
            simp (config := { decide := true }) [ValueType.zero,
              show 3 < 2 + (locals.length + 1 + 1) by omega,
              show 2 < 2 + (locals.length + 1 + 1) by omega]
          all_goals cases vy <;> try rfl
          all_goals cases vx <;> simp [pos]

/-- Identify helpers by complete normalized bodies and signatures. Absolute
indices include imports. The public helper itself remains callable. -/
def site (m : Module) : Context.Rule m
  | .localGet x, .call id :: tail =>
    if dom : m.imports[id]? = none then
      match h : m.funcs[id - m.imports.length]? with
      | some ⟨[.i64], .i64 :: .i64 :: rest,
          [.constI64 d, .localSet 2, .localGet 0, .localSet 1,
            .block 0 1 [.localGet 1, .localGet 2, .remUI64] [] [.i64],
            .constI64 a, .mulI64], [.i64], tid⟩ =>
        if pos : d ≠ 0 then
          ⟨_, specializeResidue (a := a) (locals := rest) (tid := tid) dom h pos x tail⟩
        else ⟨_, Context.refl _ _⟩
      | _ => ⟨_, Context.refl _ _⟩
    else ⟨_, Context.refl _ _⟩
  | .localGet x, .localGet y :: .call id :: tail =>
    if dom : m.imports[id]? = none then
      match h : m.funcs[id - m.imports.length]? with
      | some ⟨[.i64, .i64], .i64 :: .i64 :: rest,
          [.localGet 0, .constI64 d, .localSet 3, .localGet 1, .localSet 2,
            .block 0 1 [.localGet 2, .localGet 3, .divUI64] [] [.i64],
            .constI64 a, .mulI64, .addI64], [.i64], tid⟩ =>
        if pos : d ≠ 0 then
          ⟨_, specializeQuotient (a := a) (locals := rest) (tid := tid) dom h pos x y tail⟩
        else ⟨_, Context.refl _ _⟩
      | _ => ⟨_, Context.refl _ _⟩
    else ⟨_, Context.refl _ _⟩
  | _, _ => ⟨_, Context.refl _ _⟩

def edit (m : Module) := Context.walk (site m)
def calls := Context.pass edit

end LeanExe.Optimization.Specialize
