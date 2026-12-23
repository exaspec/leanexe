module

public import DirectX86.ControlSpan

/-! A single list of frame words has the same local indices as the
interpreter's parameter and local lists. Preserve all control outcomes,
including the caller's locals when an exception escapes a call. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control.Flat
open LeanExe.X86.Slot

def pack (s : Locals) : Locals := ⟨s.params ++ s.locals, [], s.values⟩

@[simp] theorem values (s : Locals) : (pack s).values = s.values := rfl

theorem get (s : Locals) (i : Nat) : (pack s).get i = s.get i := by
  simp only [pack, Locals.get, List.length_append, List.length_nil, Nat.add_zero]
  by_cases h : i < s.params.length
  · simp [h, show i < s.params.length+s.locals.length by omega]
  · simp [h, List.getElem?_append_right (Nat.le_of_not_lt h)]

theorem set (s : Locals) (i : Nat) (v : Value) :
    (pack s).set? i v = (s.set? i v).map pack := by
  simp only [pack, Locals.set?, List.length_append, List.length_nil, Nat.add_zero]
  by_cases h : i < s.params.length
  · simp [pack, h, show i < s.params.length+s.locals.length by omega]
  · by_cases hi : i < s.params.length+s.locals.length <;>
      simp [pack, h, hi, List.set_append_right i v (Nat.le_of_not_lt h)]

variable {α : Type}

def out : Continuation α → Continuation α
  | .Fallthrough st s => .Fallthrough st (pack s)
  | .Break i st s => .Break i st (pack s)
  | .Throwing tag xs st s => .Throwing tag xs st (pack s)
  | c => c

theorem exhausted {c : Continuation α} : out c = .OutOfFuel ↔ c = .OutOfFuel := by
  cases c <;> simp [out]

def One (i : Instruction) : Prop :=
  ∀ {α : Type} (fuel : Nat) (m : Module) (st : Store α) (s : Locals) (host : HostEnv α),
    execOne fuel m st (pack s) i host = out (execOne fuel m st s i host)

def Uniform (p : Program) : Prop :=
  ∀ {α : Type} (fuel : Nat) (m : Module) (st : Store α) (s : Locals) (host : HostEnv α),
    exec fuel m st (pack s) p host = out (exec fuel m st s p host)

theorem empty : Uniform [] := by
  intro α fuel m st s host
  rw [exec, exec]
  rfl

theorem cons {i : Instruction} {p : Program} (h : One i) (t : Uniform p) :
    Uniform (i :: p) := by
  intro α fuel m st s host
  rw [exec, exec, h]
  cases e : execOne fuel m st s i host
  case Fallthrough => exact t _ _ _ _ _
  all_goals rfl

theorem append {p q : Program} (a : Uniform p) (b : Uniform q) : Uniform (p ++ q) := by
  intro α fuel m st s host
  rw [exec_append, exec_append, a]
  cases e : exec fuel m st s p host
  case Fallthrough => exact b _ _ _ _ _
  all_goals rfl

theorem localRead (i : Nat) : One (.localGet i) := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ =>
    simp only [execOne.eq_def, get]
    cases s.get i <;> rfl

theorem localWrite (i : Nat) (tee : Bool) :
    One (if tee then .localTee i else .localSet i) := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ =>
    cases tee <;> simp only [Bool.false_eq_true, ↓reduceIte, execOne.eq_def, values]
    all_goals
      cases s.values with
      | nil => rfl
      | cons v _ => simp only [set]; cases s.set? i v <;> rfl

theorem call (idx : Nat) : One (.call idx) := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ f =>
    simp only [execOne.eq_def, values]
    cases run f m idx st s.values host <;> rfl

#print axioms get
#print axioms set
#print axioms localWrite
#print axioms call

end LeanExe.X86.Native.Control.Flat
