module

public import LeanExe.Optimization.Invariant

@[expose] public section

/-! Remove an element check dominated by the exit test of a counted loop.
Use a block in place of the conditional to preserve the control depth of
the selected arm, including its fuel, traps and branch labels. -/

namespace LeanExe.Optimization.Bounds

open Wasm Stable

def Below (i n : Nat) (s : Locals) : Prop :=
  ∃ x y : UInt64, s.get i = some (.i64 x) ∧ s.get n = some (.i64 y) ∧ x < y

def Copy (a b : Nat) (s : Locals) : Prop := s.get a = s.get b

variable {i n b t : Nat} {p q : Program}

theorem remove (ne : t ≠ n) (yes no tail : Program) (r : Nat) (rt : List ValueType) :
    Under (Below i n)
      (.localGet i :: .localTee t :: .localGet n :: .ltUI64 :: .iff 0 r yes no [] rt :: tail)
      (.localGet i :: .localSet t :: .block 0 r yes [] rt :: tail) := by
  intro f m σ st s env inv
  obtain ⟨x, y, hi, hn, lt⟩ := inv
  cases f with
  | zero => apply Or.inl; simp only [exec, execOne.eq_def]
  | succ f =>
    let init : Locals := { s with values := .i64 x :: s.values }
    cases update : init.set? t (.i64 x) with
    | none =>
      simp only [exec, execOne.eq_def, hi, init] at *
      rw [update]
      exact .inr ⟨_, _, rfl, rfl⟩
    | some u =>
      have read := read_set (i := n) update
      have stack := stack_set update
      simp only [init, get_stack, ite_eq_right ne, hn] at read stack update
      simp only [exec, execOne.eq_def, hi, update, read, stack, lt, ↓reduceIte]
      exact .inl rfl

def header (i b : Nat) (p : Program) : Program :=
  .localGet i :: .localGet b :: .geUI64 :: .br_if 1 :: p

theorem enter (h : Under (Below i n) p q) :
    Under (Copy n b) (header i b p) (header i b q) := by
  intro f m σ st s env same
  cases f with
  | zero => apply Or.inl; simp only [header, exec, execOne.eq_def]
  | succ f =>
    cases hi : s.get i with
    | none => apply Or.inl; simp only [header, exec, execOne.eq_def, hi]
    | some a =>
      cases hb : s.get b with
      | none => apply Or.inl; simp only [header, exec, execOne.eq_def, get_stack, hi, hb]
      | some v =>
        simp only [header, exec, execOne.eq_def, get_stack, hi, hb]
        cases v <;> try exact .inl rfl
        cases a <;> try exact .inl rfl
        rename_i y x
        by_cases ge : x ≥ y
        · simp only [ite_eq_left ge]; exact .inl rfl
        · simp only [ite_eq_right ge]
          exact h (f+1) m st s env ⟨x,y,hi,same.trans hb,UInt64.not_le.mp ge⟩

theorem establish (h : Under (Copy n b) p q) :
    SameCode (.localGet n :: .localSet b :: p) (.localGet n :: .localSet b :: q) := by
  intro f m σ st s env
  cases f with
  | zero => apply Or.inl; simp only [exec, execOne.eq_def]
  | succ f =>
    cases hn : s.get n with
    | none => apply Or.inl; simp only [exec, execOne.eq_def, hn]
    | some x =>
      let init : Locals := { s with values := x :: s.values }
      cases update : init.set? b x with
      | none =>
        simp only [init] at update
        apply Or.inl; simp only [exec, execOne.eq_def, hn, update]
      | some u =>
        have a := read_set (i := n) update
        have c := read_set (i := b) update
        simp only [init, get_stack, hn, ite_self, ↓reduceIte] at a c update
        simp only [exec, execOne.eq_def, hn, update]
        exact h (f+1) m st _ env (a.trans c.symm)

theorem keep {op : Instruction} {P : Locals → Prop}
    (a : Op i op) (c : Op n op)
    (pres : ∀ s u : Locals, P s → u.get i = s.get i → u.get n = s.get n → P u)
    (h : Under P p q) : Under P (op :: p) (op :: q) := by
  apply h.cons
  intro f m σ st s env st' t inv e
  have x := a f m st s env
  have y := c f m st s env
  rw [e] at x y
  exact pres s t inv x y

/-- Search across instructions which preserve both slots in the fact. -/
abbrev Try (P : Locals → Prop) := (p : Program) → Option { q : Program // Under P p q }

def seek (i n : Nat) (P : Locals → Prop)
    (pres : ∀ s u : Locals, P s → u.get i = s.get i → u.get n = s.get n → P u)
    (rule : Try P) : Try P
  | [] => none
  | op :: tail =>
    match rule (op :: tail) with
    | some out => some out
    | none => do
      let a ← checkOp i 8 op
      let b ← checkOp n 8 op
      let out ← seek i n P pres rule tail
      return ⟨op :: out.val, keep a.down b.down pres out.property⟩

def test (i n : Nat) : Try (Below i n)
  | .localGet j :: .localTee tmp :: .localGet k :: .ltUI64 ::
      .iff 0 r yes no [] rt :: tail =>
    if h : i = j ∧ n = k ∧ tmp ≠ n then
      some ⟨.localGet j :: .localSet tmp :: .block 0 r yes [] rt :: tail, by
        obtain ⟨rfl,rfl,ne⟩ := h
        exact remove ne yes no tail r rt⟩
    else none
  | _ => none

def iteration (i n : Nat) : Try (Below i n) :=
  seek i n (Below i n) (by
    rintro s t ⟨x,y,hx,hy,lt⟩ a b
    exact ⟨x,y,a.trans hx,b.trans hy,lt⟩) (test i n)

def loop (n b : Nat) : Try (Copy n b)
  | .block 0 0 [.loop 0 0 (.localGet i :: .localGet j :: .geUI64 :: .br_if 1 :: rest) [] []]
      [] [] :: tail =>
    if h : j = b then do
      let out ← iteration i n rest
      let saved ← Stable.check n (header i j rest)
      let bound ← Stable.check j (header i j rest)
      return ⟨.block 0 0 [.loop 0 0 (header i j out.val)] :: tail, by
        subst b
        apply (enter out.property).atLoop
        intro f m σ st s env st' t vs inv e
        have a := saved.down f m st s env
        have c := bound.down f m st s env
        rw [e] at a c
        change t.get n = s.get n at a
        change t.get j = s.get j at c
        exact a.trans (Eq.trans inv c.symm)⟩
    else none
  | _ => none

def counted : Rule
  | .localGet n, .localSet b :: rest =>
    let findLoop := seek n b (Copy n b)
      (fun _ _ inv a c => a.trans (Eq.trans inv c.symm)) (loop n b)
    match findLoop rest with
    | some out => ⟨_, establish out.property⟩
    | none => ⟨_, SameCode.refl _⟩
  | _, _ => ⟨_, SameCode.refl _⟩

def eliminate := Rewrite.thenDo (walk fixed) (walk counted)

end LeanExe.Optimization.Bounds
