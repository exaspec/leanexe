module

public import LeanExe.Optimization.Flow

@[expose] public section

/-! A forward abstract state justifies rewriting the suffix of a program.
A known branch still executes in a block, preserving labels and fuel. -/

namespace LeanExe.Optimization.Interval

open Wasm

variable {a b : State} {s : Locals} {i : Nat} {r : Range}

theorem slot (ok : Fits a s) (h : get a.slots i = some r) :
    ∃ x, s.get i = some (.i64 x) ∧ Contains r x := by
  have e := ok.1 i
  rw [h] at e
  exact e

theorem peek (ok : Fits a s) (h : head a.stack = some r) :
    ∃ x vs, s.values = .i64 x :: vs ∧ Contains r x := by
  have e := ok.2
  cases eq : s.values with
  | nil =>
    rw [eq] at e
    cases hs : a.stack <;> simp [hs, head, Stack] at h e
  | cons v vs =>
    rw [eq] at e
    have p := (pop e).1
    rw [h] at p
    obtain ⟨x,hx,u⟩ := p
    cases hx
    exact ⟨_,_,rfl,u⟩

theorem zero (h : get a.slots i = some r) (known : r.hi = 0 ∨ 0 < r.lo)
    (n : Nat) (rt : List ValueType) (yes no tail : Program) :
    Under (Fits a) (.localGet i :: .eqzI64 :: .iff 0 n yes no [] rt :: tail)
      (.block 0 n (if r.hi = 0 then yes else no) [] rt :: tail) := by
  intro f m σ st s env ok
  obtain ⟨x,hx,lo,hi⟩ := slot ok h
  have iff : x = 0 ↔ r.hi = 0 := by
    rw [← UInt64.toNat_inj]
    change x.toNat = 0 ↔ _
    omega
  apply Or.inl
  cases f <;> by_cases z : r.hi = 0 <;> simp only [exec, execOne.eq_def, hx, iff, z, ↓reduceIte] <;> rfl

/-- The upper bound is essential. A positive i64 such as 2^32 can wrap
to a false i32 condition. -/
theorem truth (h : get a.slots i = some r) (lo : 0 < r.lo) (hi : r.hi < 2^32)
    (n : Nat) (rt : List ValueType) (yes no tail : Program) :
    Under (Fits a) (.localGet i :: .wrapI64 :: .iff 0 n yes no [] rt :: tail)
      (.block 0 n yes [] rt :: tail) := by
  intro f m σ st s env ok
  obtain ⟨x,hx,l,u⟩ := slot ok h
  have small := Nat.lt_of_le_of_lt u hi
  have nz : UInt32.ofNat (x.toNat % 2^32) ≠ 0 := by
    rw [Nat.mod_eq_of_lt small, Ne, ← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' small]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le lo l)
  apply Or.inl
  cases f <;> simp only [exec, execOne.eq_def, hx, ite_eq_left nz]

/-- An unsigned size guard known to be false. Keep the producer intact,
including any possible trap and the write of a preceding local.tee. -/
theorem safe (h : head a.stack = some r) (c : UInt64) (lt : r.hi < c.toNat)
    (bad tail : Program) :
    Under (Fits a) (.constI64 c :: .geUI64 :: .iff 0 0 bad [] :: tail) (.drop :: tail) := by
  intro f m σ st s env ok
  obtain ⟨x,vs,hx,_,hi⟩ := peek ok h
  have below : ¬ x ≥ c := UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt hi lt))
  apply Or.inl
  cases f <;> simp [exec, execOne.eq_def, hx, below]

/-- A value known to lie in [0,1] is its own nonzero flag. -/
theorem flag (h : head a.stack = some r) (small : r.hi ≤ 1) (tail : Program) :
    Under (Fits a) (.constI64 0 :: .neI64 :: tail) (.wrapI64 :: tail) := by
  intro f m σ st s env ok
  obtain ⟨x,vs,hx,_,hi⟩ := peek ok h
  have one : x = 0 ∨ x = 1 := by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj (a := x) (b := 1)]
    change x.toNat = 0 ∨ x.toNat = 1
    omega
  apply Or.inl
  cases f <;> rcases one with rfl | rfl <;> simp only [exec, execOne.eq_def, hx] <;> rfl

abbrev Edit (a : State) := (op : Instruction) → (tail : Program) →
  { q : Program // Under (Fits a) (op :: tail) q }

theorem same (a : State) (p : Program) : Under (Fits a) p p := by
  intro f m σ st s env ok
  exact .inl rfl

def reduce (a : State) : Edit a
  | .localGet i, .wrapI64 :: .iff 0 n yes no [] rt :: tail =>
    match h : get a.slots i with
    | some r =>
      if known : 0 < r.lo ∧ r.hi < 2^32 then ⟨_, truth h known.1 known.2 n rt yes no tail⟩
      else ⟨_, same _ _⟩
    | none => ⟨_, same _ _⟩
  | .localGet i, .eqzI64 :: .iff 0 n yes no [] rt :: tail =>
    match h : get a.slots i with
    | some r =>
      if known : r.hi = 0 ∨ 0 < r.lo then ⟨_, zero h known n rt yes no tail⟩
      else ⟨_, same _ _⟩
    | none => ⟨_, same _ _⟩
  | .constI64 c, .geUI64 :: .iff 0 0 bad [] [] [] :: tail =>
    match h : head a.stack with
    | some r =>
      if lt : r.hi < c.toNat then ⟨_, safe h c lt bad tail⟩
      else ⟨_, same _ _⟩
    | none => ⟨_, same _ _⟩
  | .constI64 0, .neI64 :: tail =>
    match h : head a.stack with
    | some r =>
      if small : r.hi ≤ 1 then ⟨_, flag h small tail⟩
      else ⟨_, same _ _⟩
    | none => ⟨_, same _ _⟩
  | _, _ => ⟨_, same _ _⟩

theorem cons {op : Instruction} {p q : Program} (go : Transfer a op b)
    (rest : Under (Fits b) p q) : Under (Fits a) (op :: p) (op :: q) := by
  intro f m σ st s env ok
  simp only [exec]
  cases e : execOne f m st s op env with
  | Fallthrough st' t => exact rest f m st' t env (go f m st s env st' t ok e)
  | _ => exact .inl rfl

abbrev Transform := (a : State) → (p : Program) → {q : Program // Under (Fits a) p q}

theorem combine {op other : Instruction} {p q u : Program}
    (inner : ∀ f m, SimOne f m m op other) (advance : Transfer a other b)
    (rest : Under (Fits b) p q) (edit : Under (Fits a) (other :: q) u) :
    Under (Fits a) (op :: p) u := by
  intro f m σ st s env ok
  exact (Sim.cons (inner f m) (SameCode.refl p f m) st s env).trans
    ((cons advance rest f m st s env ok).trans (edit f m st s env ok))

/-- The tail sees facts about execution of the source. The head rule
can then rely on the same incoming facts with the already optimized tail. -/
def scan (inside : RewriteOp) : Transform
  | a, [] => ⟨[], same a []⟩
  | a, op :: tail =>
    let inner := inside op
    let next := step a inner.val
    let rest := scan inside next.val tail
    let out := reduce a inner.val rest.val
    ⟨out.val, combine inner.property next.property rest.property out.property⟩

def straight (inside : RewriteOp) : Rewrite := fun p =>
  let out := scan inside {} p
  ⟨out.val, by
    intro f m σ st s env
    exact out.property f m st s env (empty s)⟩

def fold : Rewrite := straight (nested straight 64)

end LeanExe.Optimization.Interval
