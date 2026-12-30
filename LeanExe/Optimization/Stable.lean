module

public import LeanExe.Optimization.Bounds

@[expose] public section

/-! A checked frame condition for loop facts. A call can affect the
store and stack but cannot write a slot in its caller's frame. -/

namespace LeanExe.Optimization.Stable

open Wasm LeanExe.ProofKit.Locals

variable {σ : Type} {i j : Nat} {s t : Locals} {v : Value}

theorem read_set (ok : s.set? j v = some t) :
    t.get i = if j = i then some v else s.get i := by
  have range : j < (s.params ++ s.locals).length := by
    simp only [List.length_append]
    unfold Locals.set? at ok
    split at ok
    · omega
    · split at ok <;> first | omega | contradiction
  obtain ⟨u, eq, frame, _⟩ := set?_append s j v range
  rw [ok] at eq
  cases eq
  rw [get_append, frame, get_append]
  split
  · subst i
    exact List.getElem?_set_self range
  · exact List.getElem?_set_ne (by assumption)

theorem stack_set (ok : s.set? j v = some t) : t.values = s.values := by
  unfold Locals.set? at ok
  split at ok
  · cases ok; rfl
  · split at ok <;> cases ok; rfl

theorem get_stack (s : Locals) (vs : List Value) (i : Nat) :
    ({s with values := vs} : Locals).get i = s.get i := rfl

def Holds (i : Nat) (s : Locals) : Continuation σ → Prop
  | .Fallthrough _ t | .Break _ _ t => t.get i = s.get i
  | _ => True

def Op (i : Nat) (op : Instruction) : Prop :=
  ∀ (f : Nat) (m : Module) {σ : Type} (st : Store σ) (s : Locals) (env : HostEnv σ),
    Holds i s (execOne f m st s op env)

def Code (i : Nat) (p : Program) : Prop :=
  ∀ (f : Nat) (m : Module) {σ : Type} (st : Store σ) (s : Locals) (env : HostEnv σ),
    Holds i s (exec f m st s p env)

theorem cons {op : Instruction} {tail : Program} (a : Op i op) (b : Code i tail) :
    Code i (op :: tail) := by
  intro f m σ st s env
  have h := a f m st s env
  simp only [exec]
  cases eq : execOne f m st s op env <;> rw [eq] at h
  case Fallthrough st' s' =>
    change Holds i s (exec f m st' s' tail env)
    have last := b f m st' s' env
    cases he : exec f m st' s' tail env <;> rw [he] at last <;>
      simp only [Holds] at * <;> first | trivial | exact last.trans h
  all_goals exact h

theorem branch {yes no : Program} (a : Code i yes) (b : Code i no)
    (p r : Nat) (pt rt : List ValueType) : Op i (.iff p r yes no pt rt) := by
  intro f m σ st s env
  cases f with
  | zero => simp only [execOne.eq_def, Holds]
  | succ f =>
    simp only [execOne.eq_def]
    split
    next _ c vs _ =>
      have sel : Code i (if c ≠ 0 then yes else no) := by split <;> assumption
      have h := sel f m st { s with values := vs } env
      cases eq : exec f m st { s with values := vs } (if c ≠ 0 then yes else no) env <;>
        rw [eq] at h <;> simp only [Holds, get_stack] at * <;> try assumption
      case Break k _ _ => cases k <;> exact h
    next => trivial

theorem block {body : Program} (a : Code i body) (p r : Nat) (pt rt : List ValueType) :
    Op i (.block p r body pt rt) := by
  intro f m σ st s env
  have h := branch a a p r pt rt f m st { s with values := .i32 0 :: s.values } env
  cases f <;> simp only [execOne.eq_def, ite_self] at h ⊢ <;> exact h

theorem loop {body : Program} (a : Code i body) (p r : Nat) (pt rt : List ValueType) :
    Op i (.loop p r body pt rt) := by
  intro f
  induction f with
  | zero => intro m σ st s env; simp only [execOne.eq_def, Holds]
  | succ n ih =>
    intro m σ st s env
    rw [execOne_loop_succ n m st s env p r body pt rt]
    have h := a n m st s env
    cases e : exec n m st s body env <;> rw [e] at h <;> try exact h
    case Break k t u =>
      cases k with
      | succ => exact h
      | zero =>
        have follow : ∀ {v : Locals} {c : Continuation σ}, v.get i = s.get i → Holds i v c →
            Holds i s c := by
          intro v c eq ok
          cases c <;> simp only [Holds] at * <;> first | exact ok.trans eq | trivial
        exact follow (v := _) (by rw [get_stack]; exact h) (ih m t _ env)

macro "stable_plain" : tactic => `(tactic|
  (intro f m σ st s env
   cases f <;> simp only [execOne.eq_def] <;> (repeat' split) <;> first | rfl | trivial))

theorem write (ne : j ≠ i) : Op i (.localSet j) ∧ Op i (.localTee j) := by
  constructor <;> intro f m σ st s env <;> cases f <;>
    simp only [execOne.eq_def] <;> (repeat' split) <;>
    first | trivial | (rename_i ok; exact (read_set (i := i) ok).trans (ite_eq_right ne))

def scan (i : Nat) (one : (op : Instruction) → Option (PLift (Op i op))) :
    (p : Program) → Option (PLift (Code i p))
  | [] => some ⟨by intro f m σ st s env; simp only [exec, Holds]⟩
  | op :: tail => do
    let a ← one op
    let b ← scan i one tail
    return ⟨cons a.down b.down⟩

/-- Checking loop setup can cross initialization stores and nested
loops. Keep the original narrower search for invariant motion. -/
def inspectWith (setup : Bool) (i : Nat)
    (extra : (op : Instruction) → Option (PLift (Op i op))) :
    Nat → (op : Instruction) → Option (PLift (Op i op))
  | 0, _ => none
  | n+1, .block p r body pt rt => do
    let a ← scan i (inspectWith setup i extra n) body
    return ⟨block a.down p r pt rt⟩
  | n+1, .loop p r body pt rt => do
    guard setup
    let h ← scan i (inspectWith setup i extra n) body
    return ⟨loop h.down p r pt rt⟩
  | _+1, .store64 _ => if setup then some ⟨by stable_plain⟩ else none
  | n+1, .iff p r yes no pt rt => do
    let a ← scan i (inspectWith setup i extra n) yes
    let b ← scan i (inspectWith setup i extra n) no
    return ⟨branch a.down b.down p r pt rt⟩
  | _+1, .localSet j => if h : j ≠ i then some ⟨(write h).1⟩ else none
  | _+1, .localTee j => if h : j ≠ i then some ⟨(write h).2⟩ else none
  | _+1, .localGet _ => some ⟨by stable_plain⟩
  | _+1, .constI64 _ => some ⟨by stable_plain⟩
  | _+1, .call _ => some ⟨by stable_plain⟩
  | _+1, .br _ => some ⟨by stable_plain⟩
  | _+1, .br_if _ => some ⟨by stable_plain⟩
  | _+1, .eqzI64 => some ⟨by stable_plain⟩
  | _+1, .ltUI64 => some ⟨by stable_plain⟩
  | _+1, .geUI64 => some ⟨by stable_plain⟩
  | _+1, .addI64 => some ⟨by stable_plain⟩
  | _+1, .divUI64 => some ⟨by stable_plain⟩
  | _+1, .wrapI64 => some ⟨by stable_plain⟩
  | _+1, .extendUI32 => some ⟨by stable_plain⟩
  | _+1, .load8U _ => some ⟨by stable_plain⟩
  | _+1, .load64 _ => some ⟨by stable_plain⟩
  | _+1, .andI64 => some ⟨by stable_plain⟩
  | _+1, .leUI64 => some ⟨by stable_plain⟩
  | _+1, .shlI64 => some ⟨by stable_plain⟩
  | _+1, op => extra op

def inspect (setup : Bool) (i : Nat) := inspectWith setup i fun _ => none

def checkOp := inspect false

def check (i : Nat) := scan i (checkOp i 8)

end LeanExe.Optimization.Stable
