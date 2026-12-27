module

public import LeanExe.Optimization.Specialize
public import LeanExe.Optimization.Stable

@[expose] public section

/-! Replace direct integer calls inside loops.  Result blocks preserve the fuel needed
by the callee and by the affine function reached through a wrapper.  The shift sequence
can reuse its input slot when the caller replaces that slot with the result. -/

namespace LeanExe.Optimization.IntegerCalls

open Wasm Specialize

def direct (a b : UInt64) (locals : List ValueType) (typeIdx : Option Nat) : Wasm.Function :=
  { params := [.i64], results := [.i64], locals, typeIdx
    body := [.localGet 0, .constI64 a, .mulI64, .constI64 b, .addI64] }

def wrapper (a b : UInt64) (target : Nat) (locals : List ValueType) (typeIdx : Option Nat) :
    Wasm.Function :=
  { params := [.i64], results := [.i64], locals, typeIdx
    body := [.constI64 a, .constI64 b, .localGet 0, .call target] }

def affine (locals : List ValueType) (typeIdx : Option Nat) : Wasm.Function :=
  { params := [.i64, .i64, .i64], results := [.i64], locals, typeIdx
    body := [.localGet 0, .localGet 2, .mulI64, .localGet 1, .addI64] }

variable {m : Module} {id target : Nat} {a b c : UInt64}
    {locals slots : List ValueType} {tid ty : Option Nat}

theorem inlineDirect (internal : m.imports[id]? = none)
    (fn : m.funcs[id - m.imports.length]? = some (direct a b locals tid))
    (x : Nat) (tail : Program) :
    Context.Same m (.localGet x :: .call id :: tail)
      (.localGet x :: one [.constI64 a] :: .mulI64 :: .constI64 b :: .addI64 :: tail) := by
  intro fuel σ st s env
  apply Or.inl
  cases fuel with
  | zero => simp only [exec, execOne.eq_def]
  | succ f =>
    cases hx : s.get x with
    | none => simp only [exec, execOne.eq_def, hx]
    | some v =>
      cases f <;> simp only [exec, execOne.eq_def, hx, run_eq internal, fn, direct, one,
        Wasm.Function.toLocals, Wasm.Function.numParams]
      all_goals cases v <;> rfl

theorem inlineWrapper (internal : m.imports[id]? = none)
    (fn : m.funcs[id - m.imports.length]? = some (wrapper a b target locals tid))
    (dom : m.imports[target]? = none)
    (callee : m.funcs[target - m.imports.length]? = some (affine slots ty))
    (x : Nat) (tail : Program) :
    Context.Same m (.localGet x :: .call id :: tail)
      (.localGet x :: one [one [.constI64 a]] :: .mulI64 :: .constI64 b :: .addI64 :: tail) := by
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
        simp only [exec, execOne.eq_def, hx, run_eq internal, fn, run_eq dom, callee,
          wrapper, affine, one, Wasm.Function.toLocals, Wasm.Function.numParams]
        all_goals cases v <;> first | rfl | simp [UInt64.mul_comm]

def shifted (a b c : UInt64) (locals : List ValueType) (typeIdx : Option Nat) : Wasm.Function :=
  { params := [.i64], results := [.i64], locals := .i64 :: .i64 :: locals, typeIdx
    body := [.localGet 0, .localGet 0, .constI64 a, .shlI64, .xorI64, .localTee 1,
      .localGet 1, .constI64 b, .shrUI64, .xorI64, .localTee 2,
      .localGet 2, .constI64 c, .shlI64, .xorI64] }

def shiftedAt (a b c : UInt64) (x : Nat) (tail : Program) : Program :=
  .localGet x :: one [.localGet x] :: .constI64 a :: .shlI64 :: .xorI64 :: .localTee x ::
    .localGet x :: .constI64 b :: .shrUI64 :: .xorI64 :: .localTee x ::
    .localGet x :: .constI64 c :: .shlI64 :: .xorI64 :: .localSet x :: tail

set_option maxHeartbeats 1300000 in
theorem inlineShifted (internal : m.imports[id]? = none)
    (fn : m.funcs[id - m.imports.length]? = some (shifted a b c locals tid))
    (x : Nat) (tail : Program) :
    Context.Same m (.localGet x :: .call id :: .localSet x :: tail)
      (shiftedAt a b c x tail) := by
  intro fuel σ st s env
  apply Or.inl
  cases fuel with
  | zero => simp only [shiftedAt, exec, execOne.eq_def]
  | succ f =>
    cases hx : s.get x with
    | none => simp only [shiftedAt, exec, execOne.eq_def, hx]
    | some v =>
      cases f <;> simp only [exec, execOne.eq_def, hx, Stable.get_stack, run_eq internal, fn,
        shiftedAt, shifted, one, Wasm.Function.toLocals, Wasm.Function.numParams]
      all_goals cases v <;> try rfl
      all_goals
        have small : 2 < 1 + (locals.length + 1 + 1) := by omega
        have mid : 1 < 1 + (locals.length + 1 + 1) := by omega
        by_cases p : x < s.params.length
        · simp [ValueType.zero, small, mid, p, List.set_set]
        · have q : x < s.params.length + s.locals.length := by
            by_cases nq : x < s.params.length + s.locals.length
            · exact nq
            simp [p, nq] at hx
          have q' : x - s.params.length < s.locals.length := by omega
          simp [ValueType.zero, small, mid, p, q, q', List.set_set]

def site (m : Module) : Context.Rule m
  | .localGet x, .call id :: tail =>
    if internal : m.imports[id]? = none then
      match fn : m.funcs[id - m.imports.length]? with
      | some ⟨[.i64], locals, [.localGet 0, .constI64 a, .mulI64, .constI64 b, .addI64],
          [.i64], tid⟩ =>
        ⟨_, inlineDirect (a := a) (b := b) (locals := locals) (tid := tid) internal fn x tail⟩
      | some ⟨[.i64], locals, [.constI64 a, .constI64 b, .localGet 0, .call target],
          [.i64], tid⟩ =>
        if dom : m.imports[target]? = none then
          match callee : m.funcs[target - m.imports.length]? with
          | some ⟨[.i64, .i64, .i64], slots,
              [.localGet 0, .localGet 2, .mulI64, .localGet 1, .addI64], [.i64], ty⟩ =>
            ⟨_, inlineWrapper (a := a) (b := b) (locals := locals) (tid := tid)
              (slots := slots) (ty := ty) internal fn dom callee x tail⟩
          | _ => ⟨_, Context.refl _ _⟩
        else ⟨_, Context.refl _ _⟩
      | some ⟨[.i64], .i64 :: .i64 :: locals,
          [.localGet 0, .localGet 0, .constI64 a, .shlI64, .xorI64, .localTee 1,
           .localGet 1, .constI64 b, .shrUI64, .xorI64, .localTee 2,
           .localGet 2, .constI64 c, .shlI64, .xorI64], [.i64], tid⟩ =>
        match tail with
        | .localSet y :: rest =>
          if h : y = x then
            ⟨shiftedAt a b c x rest, by
              subst y
              exact inlineShifted (locals := locals) (tid := tid) internal fn x rest⟩
          else ⟨_, Context.refl _ _⟩
        | _ => ⟨_, Context.refl _ _⟩
      | _ => ⟨_, Context.refl _ _⟩
    else ⟨_, Context.refl _ _⟩
  | _, _ => ⟨_, Context.refl _ _⟩

def edit (m : Module) := Context.inLoops (site m)

end LeanExe.Optimization.IntegerCalls
