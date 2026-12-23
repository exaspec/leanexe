module

public import DirectX86.Lower

@[expose] public section

/-! Recognize the code emitted by Verified.Compile for nested comparisons
of word parameters. Each level stores its result in its own scratch slot. -/

namespace LeanExe.X86

open Wasm

inductive Decision (n : Nat) where
  | arg (i : Fin n)
  | lt (i j : Fin n) (yes no : Decision n)
  deriving Repr, DecidableEq

namespace Decision

variable {n : Nat}

def eval (args : Fin n → UInt64) : Decision n → UInt64
  | .arg i => args i
  | .lt i j yes no => if args i < args j then yes.eval args else no.eval args

def depth : Decision n → Nat
  | .arg _ => 0
  | .lt _ _ yes no => 1 + max yes.depth no.depth

/-- The comparison is extended and tested for zero. The first Wasm
arm consequently computes the false case. -/
def code (slot : Nat) : Decision n → Program
  | .arg i => [.localGet i]
  | .lt i j yes no =>
    [.localGet i, .localGet j, .ltUI64, .extendUI32, .eqzI64,
      .iff 0 0 (no.code (slot+1) ++ [.localSet slot]) (yes.code (slot+1) ++ [.localSet slot]) [] [],
      .localGet slot]

def leaf (n : Nat) : Program → Option (Decision n)
  | [.localGet i] => if h : i < n then some (.arg ⟨i, h⟩) else none
  | _ => none

def arm (slot : Nat) (body : Program) : Option Program :=
  match body.reverse with
  | .localSet i :: rest => if i = slot then some rest.reverse else none
  | _ => none

def parse (n : Nat) : Nat → Nat → Program → Option (Decision n)
  | 0, _, p => leaf n p
  | fuel+1, slot, p => match p with
    | [.localGet i, .localGet j, .ltUI64, .extendUI32, .eqzI64,
        .iff 0 0 left right [] [], .localGet k] => do
      if h : i < n ∧ j < n ∧ k = slot then
        let yes ← parse n fuel (slot+1) (← arm slot right)
        let no ← parse n fuel (slot+1) (← arm slot left)
        return .lt ⟨i, h.1⟩ ⟨j, h.2.1⟩ yes no
      else none
    | _ => leaf n p

theorem leaf_ok {body : Program} {t : Decision n} (slot fuel : Nat) (h : leaf n body = some t) :
    body = t.code slot ∧ t.depth ≤ fuel := by
  unfold leaf at h
  split at h <;> try contradiction
  split at h <;> cases h
  exact ⟨rfl, Nat.zero_le _⟩

theorem arm_ok {slot : Nat} {body p : Program} (h : arm slot body = some p) :
    body = p ++ [.localSet slot] := by
  unfold arm at h
  split at h <;> try contradiction
  rename_i i rest hr
  split at h <;> try contradiction
  rename_i eq
  cases h
  simpa [eq] using congrArg List.reverse hr

theorem parse_ok {body : Program} {fuel slot : Nat} {t : Decision n}
    (h : parse n fuel slot body = some t) : body = t.code slot ∧ t.depth ≤ fuel := by
  induction fuel generalizing slot body t with
  | zero => exact leaf_ok slot 0 h
  | succ fuel ih =>
    simp only [parse] at h
    split at h
    · split at h <;> try contradiction
      rename_i valid
      obtain ⟨_, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hyes, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hn, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hno, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst t
      obtain ⟨ey, dy⟩ := ih hyes
      obtain ⟨en, dn⟩ := ih hno
      obtain ⟨_, _, rfl⟩ := valid
      rw [arm_ok hy, arm_ok hn, ey, en]
      exact ⟨rfl, by simp only [depth]; omega⟩
    · exact leaf_ok slot _ h

#print axioms parse_ok

end Decision
end LeanExe.X86
