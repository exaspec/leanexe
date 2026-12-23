module

public import DirectX86.Defined

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

inductive Change where
  | same
  | push
  | pop
  | any
  deriving DecidableEq

def Change.after (depth : Nat) : Change → Nat
  | .same | .any => depth+1
  | .push => depth+2
  | .pop => depth

def Change.exit (calls : List CallFrame) : Change :=
  if calls.isEmpty then .same else .pop

def change : StepKind → Change
  | .instruction (.call _) => .push
  | .administrative .returnFromCall => .pop
  | _ => .same

theorem change_instruction {op : Wasm.Instruction} (ordinary : ∀ i, op ≠ .call i) :
    change (.instruction op) = .same := by
  unfold change
  split
  · rename_i eq
    exact False.elim (ordinary _ (StepKind.instruction.inj eq))
  · contradiction
  · rfl

def internal : StepKind → Bool
  | .host _ => false
  | _ => true

inductive Balanced : List StepKind → Nat → Nat → Prop where
  | nil {depth : Nat} : Balanced [] depth depth
  | cons {kind tail start stop} (ok : internal kind = true)
      (rest : Balanced tail ((change kind).after start) stop) :
      Balanced (kind :: tail) (start+1) stop

variable {m n k : Nat} {xs ys : List StepKind} {kind : StepKind}

theorem Balanced.trans (first : Balanced xs m n) (last : Balanced ys n k) :
    Balanced (xs ++ ys) m k := by
  induction first with
  | nil => exact last
  | cons ok _ ih => exact .cons ok (ih last)

theorem Balanced.tail (h : Balanced (kind::xs) (n+1) k) (eq : change kind = .same) :
    Balanced xs (n+1) k := by
  cases h with
  | cons ok rest => rw [eq] at rest; exact rest

variable {α : Type} {a b : Config α} {tag : Change}

def Closed (a : Config α) := a.store.runtime.currentModule.imports = []

def Order (a b : Config α) (tag : Change) (ks : List StepKind) :=
  tag ≠ .any → Closed a → Closed b ∧ ∀ d, Balanced ks (d+1) (tag.after d)

theorem Order.single (same : a.store.runtime = b.store.runtime)
    (sig : change kind = tag ∨ tag = .any) (ok : Closed a → internal kind = true) :
    Order a b tag [kind] := by
  intro check absent
  have eq := sig.resolve_right check
  refine ⟨by rwa [Closed,← same], fun d => .cons (ok absent) ?_⟩
  rw [eq]
  exact .nil

#print axioms Balanced.trans
#print axioms Order.single

end LeanExe.X86.Execution.Fuel
