module

public import LeanExe.Optimization.Simulation

@[expose] public section

/-! A sufficient check for carrying facts about memory over a back edge.
Track every way control can resume, including a return from a nested call.
Reject unresolved calls, effects, unsupported instructions and exhausted
analysis depth. The execution fuel is universally quantified. -/

namespace LeanExe.Optimization.ReadOnly

open Wasm

variable {σ : Type} {m : Module} {p q : Program} {op : Instruction}

/-- Non-shrinking memory suffices to replay an already valid load.
Use the stronger store equality when reusing its value. -/
inductive Policy where
  | unchanged
  | pages

variable {mode : Policy}

def Rel (st t : Store σ) : Policy → Prop
  | .unchanged => t = st
  | .pages => st.mem.pages ≤ t.mem.pages

theorem refl (s : Store σ) (mode : Policy) : Rel s s mode := by
  cases mode <;> simp [Rel]

def Holds (mode : Policy) (st : Store σ) : Continuation σ → Prop
  | .Fallthrough t _ | .Break _ t _ | .Return t _ => Rel st t mode
  | .ReturnCall .. => False
  | _ => True

theorem propagate {st t : Store σ} {c : Continuation σ} (a : Rel st t mode)
    (b : Holds mode t c) : Holds mode st c := by
  cases mode with
  | unchanged => change t = st at a; exact a ▸ b
  | pages =>
    cases c <;> simp only [Holds, Rel] at * <;> first | exact Nat.le_trans a b | assumption | trivial

def Op (m : Module) (op : Instruction) (mode : Policy := .unchanged) : Prop :=
  ∀ (fuel : Nat) {σ : Type} (st : Store σ) s env, Holds mode st (execOne fuel m st s op env)

def Code (m : Module) (p : Program) (mode : Policy := .unchanged) : Prop :=
  ∀ (fuel : Nat) {σ : Type} (st : Store σ) s env, Holds mode st (exec fuel m st s p env)

theorem cons (a : Op m op mode) (b : Code m p mode) : Code m (op :: p) mode := by
  intro f σ st s env
  have h := a f st s env
  simp only [exec]
  cases e : execOne f m st s op env <;> rw [e] at h
  case Fallthrough t u =>
    exact propagate (t := t) h (b f t u env)
  all_goals exact h

theorem branch (yes : Code m p mode) (no : Code m q mode) (a b : Nat) (pt rt : List ValueType) :
    Op m (.iff a b p q pt rt) mode := by
  intro f σ st s env
  cases f with
  | zero => simp only [execOne.eq_def, Holds]
  | succ f =>
    simp only [execOne.eq_def]
    split
    next _ c vs _ =>
      have sel : Code m (if c ≠ 0 then p else q) mode := by split <;> assumption
      have h := sel f st {s with values := vs} env
      cases e : exec f m st {s with values := vs} (if c ≠ 0 then p else q) env <;>
        rw [e] at h <;> try exact h
      case Break k t u => cases k <;> exact h
    next => trivial

theorem block (body : Code m p mode) (a b : Nat) (pt rt : List ValueType) :
    Op m (.block a b p pt rt) mode := by
  intro f σ st s env
  have h := branch body body a b pt rt f st {s with values := .i32 0 :: s.values} env
  cases f <;> simp only [execOne.eq_def, ite_self] at h ⊢ <;> exact h

theorem loop (body : Code m p mode) (a b : Nat) (pt rt : List ValueType) :
    Op m (.loop a b p pt rt) mode := by
  intro f
  induction f with
  | zero => intro σ st s env; simp only [execOne.eq_def, Holds]
  | succ n ih =>
    intro σ st s env
    rw [execOne_loop_succ n m st s env a b p pt rt]
    have h := body n st s env
    cases e : exec n m st s p env <;> rw [e] at h <;> try exact h
    case Break k t u =>
      cases k with
      | zero =>
        exact propagate (t := t) h (ih t _ env)
      | succ => exact h

theorem call {id : Nat} {fn : Wasm.Function} (localFn : m.imports[id]? = none)
    (entry : m.funcs[id - m.imports.length]? = some fn) (callee : Code m fn.body mode) :
    Op m (.call id) mode := by
  intro f σ st s env
  cases f with
  | zero => simp only [execOne.eq_def, Holds]
  | succ n =>
    simp only [execOne.eq_def, run, localFn, entry]
    have h := callee n st (fn.toLocals (s.values.take fn.numParams).reverse) env
    cases e : exec n m st (fn.toLocals (s.values.take fn.numParams).reverse) fn.body env <;>
      rw [e] at h <;> try exact h
    case Break k t u => cases k <;> first | exact h | trivial
    case ReturnCall => exact False.elim h

def scan (one : (i : Instruction) → Option (PLift (Op m i mode))) :
    (p : Program) → Option (PLift (Code m p mode))
  | [] => some ⟨by intro f σ st s env; simp only [exec, Holds]; exact refl _ _⟩
  | op :: tail => do
    let a ← one op
    let b ← scan one tail
    return ⟨cons a.down b.down⟩

macro "read_only_op" : tactic => `(tactic|
  (intro f σ st s env
   cases f <;> simp only [execOne.eq_def] <;> (repeat' split) <;> first | exact refl _ _ | trivial))

theorem growth (m : Module) : Op m .memoryGrow .pages := by
  intro f σ st s env
  cases f <;> simp only [execOne.eq_def, Mem.grow] <;> repeat' split
  all_goals simp only [Holds, Rel] <;> try first | exact Nat.le_refl _ | trivial
  all_goals split at * <;> simp_all only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] <;> grind

def inspectWith (mode : Policy) (m : Module)
    (extra : (i : Instruction) → Option (PLift (Op m i mode))) :
    Nat → (i : Instruction) → Option (PLift (Op m i mode))
  | 0, _ => none
  | n+1, .block a b p pt rt => do
    let h ← scan (inspectWith mode m extra n) p
    return ⟨block h.down a b pt rt⟩
  | n+1, .loop a b p pt rt => do
    let h ← scan (inspectWith mode m extra n) p
    return ⟨loop h.down a b pt rt⟩
  | n+1, .iff a b p q pt rt => do
    let u ← scan (inspectWith mode m extra n) p
    let v ← scan (inspectWith mode m extra n) q
    return ⟨branch u.down v.down a b pt rt⟩
  | n+1, .call id =>
    if localFn : m.imports[id]? = none then
      match e : m.funcs[id - m.imports.length]? with
      | some fn => do
        let h ← scan (inspectWith mode m extra n) fn.body
        return ⟨call localFn e h.down⟩
      | none => none
    else none
  | _+1, .memoryGrow =>
    match mode with
    | .unchanged => none
    | .pages => some ⟨growth m⟩
  | _+1, .store64 off =>
    match mode with
    | .unchanged => none
    | .pages => some ⟨by
      intro f σ st s env
      cases f <;> simp only [execOne.eq_def] <;> (repeat' split) <;> first | exact Nat.le_refl _ | trivial⟩
  | _+1, .globalSet i =>
    match mode with
    | .unchanged => none
    | .pages => some ⟨by
      intro f σ st s env
      cases f <;> simp only [execOne.eq_def] <;> (repeat' split) <;> first | exact Nat.le_refl _ | trivial⟩
  | _+1, .unreachable => some ⟨by read_only_op⟩
  | _+1, .globalGet _ => some ⟨by read_only_op⟩
  | _+1, .memorySize => some ⟨by read_only_op⟩
  | _+1, .const _ => some ⟨by read_only_op⟩
  | _+1, .eq => some ⟨by read_only_op⟩
  | _+1, .constI64 _ => some ⟨by read_only_op⟩
  | _+1, .localSet _ => some ⟨by read_only_op⟩
  | _+1, .localTee _ => some ⟨by read_only_op⟩
  | _+1, .localGet _ => some ⟨by read_only_op⟩
  | _+1, .load64 _ => some ⟨by read_only_op⟩
  | _+1, .load8U _ => some ⟨by read_only_op⟩
  | _+1, .wrapI64 => some ⟨by read_only_op⟩
  | _+1, .extendUI32 => some ⟨by read_only_op⟩
  | _+1, .addI64 => some ⟨by read_only_op⟩
  | _+1, .subI64 => some ⟨by read_only_op⟩
  | _+1, .mulI64 => some ⟨by read_only_op⟩
  | _+1, .divUI64 => some ⟨by read_only_op⟩
  | _+1, .remUI64 => some ⟨by read_only_op⟩
  | _+1, .shlI64 => some ⟨by read_only_op⟩
  | _+1, .eqz => some ⟨by read_only_op⟩
  | _+1, .eqzI64 => some ⟨by read_only_op⟩
  | _+1, .neI64 => some ⟨by read_only_op⟩
  | _+1, .leUI64 => some ⟨by read_only_op⟩
  | _+1, .ltUI64 => some ⟨by read_only_op⟩
  | _+1, .geUI64 => some ⟨by read_only_op⟩
  | _+1, .andI64 => some ⟨by read_only_op⟩
  | _+1, .br _ => some ⟨by read_only_op⟩
  | _+1, .br_if _ => some ⟨by read_only_op⟩
  | _+1, op => extra op

def inspect (mode : Policy) (m : Module) := inspectWith mode m fun _ => none

def checkOp := inspect .unchanged

def check (m : Module) := scan (checkOp m 12)

end LeanExe.Optimization.ReadOnly
