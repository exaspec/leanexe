module

public import LeanExe.Optimization.ArrayRange

@[expose] public section

/-! Forward a saved array header to a second read of the same address.
ArrayRange.seek rejects intervening changes to the store, the pointer
or the slot that holds the first result. -/

namespace LeanExe.Optimization.Reuse

open Wasm ArrayRange Under

theorem forward {m : Module} {ptr bound : Nat} (tail : Program) :
    WithMemory m (Fact Eq ptr bound)
      (.localGet ptr :: .wrapI64 :: .load64 0 :: tail) (.localGet bound :: tail) := by
  intro f σ st s env inv
  apply Or.inl
  obtain ⟨x,y,hx,hy,safe,rfl⟩ := inv
  unfold length address at hy
  unfold address at safe
  cases f <;> simp only [exec, execOne.eq_def, hx,hy,ite_eq_right safe]

def reload (m : Module) (ptr bound : Nat) : ArrayRange.Try m Eq ptr bound
  | .localGet x :: .wrapI64 :: .load64 0 :: tail =>
    if h : x = ptr then
      some ⟨.localGet bound :: tail, by subst x; exact forward tail⟩
    else none
  | _ => none

def rule (m : Module) : Context.Rule m
  | .localGet ptr, .wrapI64 :: .load64 0 :: .localSet bound :: tail =>
    if ne : bound ≠ ptr then
      match seek (reload m ptr bound) tail with
      | some out => ⟨_, save ne out.property⟩
      | none => ⟨_, Context.refl _ _⟩
    else ⟨_, Context.refl _ _⟩
  | _, _ => ⟨_, Context.refl _ _⟩

def edit (m : Module) := Context.walk (rule m)

/-- A free-list adjacency test establishes the size of the left block
including its metadata. The taken arm rereads the very same cell before
the first store. Instead use the modular distance to the right block. -/
def adjacent (base next : Nat) (off extra : UInt64) (yes no tail : Program) : Program :=
  .localGet base :: .localGet base :: .constI64 off :: .subI64 :: .wrapI64 :: .load64 0 ::
  .addI64 :: .constI64 extra :: .addI64 :: .localGet next :: .eqI64 ::
  .iff 0 0 yes no :: tail

theorem taken {m : Module} {base next : Nat} {off extra : UInt64} {p q : Program}
    (arm : ∀ f {σ : Type} (st : Store σ) s env x y,
      s.get base = some (.i64 x) → s.get next = some (.i64 y) →
      ¬ (address (x-off)).toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536 →
      x + length st.mem (x-off) + extra = y → exec f m st s p env = exec f m st s q env)
    (no tail : Program) :
    Context.Same m (adjacent base next off extra p no tail)
      (adjacent base next off extra q no tail) := by
  intro f σ st s env
  apply Or.inl
  cases f with
  | zero => simp only [adjacent,exec,execOne.eq_def]
  | succ f =>
    cases hx : s.get base with
    | none => simp only [adjacent,exec,execOne.eq_def,hx]
    | some v =>
      cases v <;> simp only [adjacent,exec,execOne.eq_def,Stable.get_stack,hx] <;> try rfl
      rename_i x
      by_cases bad : (address (x-off)).toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536
      · unfold address at bad
        simp only [ite_eq_left bad]
      have safe := bad
      unfold address at bad
      cases hy : s.get next with
      | none => simp only [ite_eq_right bad,Stable.get_stack,hy]
      | some v =>
        cases v <;> simp only [ite_eq_right bad,Stable.get_stack,hy] <;> try rfl
        rename_i y
        by_cases eq : x + length st.mem (x-off) + extra = y
        · have use := arm f st s env x y hx hy safe eq
          unfold length address at eq
          simp only [ite_eq_left eq,ite_eq_left (show (1 : UInt32) ≠ 0 by decide),use]
        · unfold length address at eq
          simp only [ite_eq_right eq, ne_eq, not_true_eq_false, ↓reduceIte]

def reloadSize (base : Nat) (off extra : UInt64) (p : Program) : Program :=
  .localGet base :: .constI64 off :: .subI64 :: .wrapI64 ::
  .localGet base :: .constI64 off :: .subI64 :: .wrapI64 :: .load64 0 ::
  .constI64 extra :: .addI64 :: p

def distance (base next : Nat) (off : UInt64) (p : Program) : Program :=
  .localGet base :: .constI64 off :: .subI64 :: .wrapI64 ::
  .localGet next :: .localGet base :: .subI64 :: p

theorem coalesce (m : Module) (base next : Nat) (off extra : UInt64) (p no tail : Program) :
    Context.Same m (adjacent base next off extra (reloadSize base off extra p) no tail)
      (adjacent base next off extra (distance base next off p) no tail) := by
  apply taken
  intro f σ st s env x y hx hy safe eq
  have eql : y - x = length st.mem (x-off) + extra := by
    rw [← eq, UInt64.add_assoc, UInt64.add_comm x, UInt64.add_sub_cancel]
  unfold length address at eql
  unfold address at safe
  cases f <;> simp only [reloadSize,distance,exec,execOne.eq_def,Stable.get_stack,hx,hy,
    ite_eq_right safe,eql]

def coalesceRule (m : Module) : Context.Rule m
  | .localGet i, .localGet j :: .constI64 off :: .subI64 :: .wrapI64 :: .load64 0 ::
      .addI64 :: .constI64 extra :: .addI64 :: .localGet next :: .eqI64 ::
      .iff 0 0 (.localGet k :: .constI64 a :: .subI64 :: .wrapI64 ::
        .localGet l :: .constI64 b :: .subI64 :: .wrapI64 :: .load64 0 ::
        .constI64 c :: .addI64 :: p) no [] [] :: tail =>
    if eq : j = i ∧ k = i ∧ l = i ∧ a = off ∧ b = off ∧ c = extra then
      ⟨adjacent i next off extra (distance i next off p) no tail, by
        rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
        exact coalesce _ _ _ _ _ _ _ _⟩
    else ⟨_,Context.refl _ _⟩
  | _,_ => ⟨_,Context.refl _ _⟩

def coalescing (m : Module) := Context.walk (coalesceRule m)

end LeanExe.Optimization.Reuse
