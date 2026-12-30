module

public import LeanExe.Optimization.Motion

@[expose] public section

namespace LeanExe.Optimization.Motion

open Wasm Stable Bounds

variable {x j k : Nat} {v : UInt64}

theorem commute (ne : k ≠ x) (tail : Program) :
    SameCode (.localGet x :: assign k v tail) (assign k v (.localGet x :: tail)) := by
  intro f m σ st s env
  cases f with
  | zero => apply Or.inl; simp only [assign, exec, execOne.eq_def]
  | succ f =>
    simp only [write, exec, execOne.eq_def (inst := .localGet x)]
    cases hx : s.get x with
    | none =>
      cases up : s.set? k (.i64 v) with
      | none => exact .inr ⟨_,_,rfl,rfl⟩
      | some u =>
        have read := read_set (i := x) up
        rw [ite_eq_right ne, hx] at read
        apply Or.inl
        simp only [read]
    | some a =>
      cases up : s.set? k (.i64 v) with
      | none =>
        unfold Locals.set? at up
        split at up
        · contradiction
        · split at up
          · contradiction
          · rename_i h h'
            simp only [Locals.set?, ite_eq_right h, ite_eq_right h']
            exact .inl rfl
      | some u =>
        have read := read_set (i := x) up
        rw [ite_eq_right ne, hx] at read
        have lift : ({s with values := a :: s.values} : Locals).set? k (.i64 v) =
            some {u with values := a :: u.values} := by
          unfold Locals.set? at up ⊢
          split at up
          · rename_i h
            cases up; rw [ite_eq_left h]
          · rename_i miss
            rw [ite_eq_right miss]
            split at up
            · rename_i h
              cases up; rw [ite_eq_left h]
            · contradiction
        apply Or.inl
        simp only [lift, read]

theorem nonzero (ne : v ≠ 0) (diff : j ≠ k) (x : Nat) (z body tail : Program)
    (r : Nat) (rt : List ValueType) :
    SameCode (assign k v (.localGet x :: .localSet j :: .localGet k :: .eqzI64 ::
      .iff 0 r z body [] rt :: tail))
      (assign k v (.localGet x :: .localSet j :: .block 0 r body [] rt :: tail)) := by
  have check : Under (fun s => s.get k = some (.i64 v))
      (.localGet k :: .eqzI64 :: .iff 0 r z body [] rt :: tail)
      (.block 0 r body [] rt :: tail) := by
    intro f m σ st s env h
    apply Or.inl
    cases f <;> simp only [exec, execOne.eq_def, h, ite_eq_right ne] <;> rfl
  have g : Op k (.localGet x) := by stable_plain
  have rest := keep g g (fun _ _ h a _ => a.trans h)
    (keep (Stable.write diff).1 (Stable.write diff).1 (fun _ _ h a _ => a.trans h) check)
  intro f m σ st s env
  cases f with
  | zero => apply Or.inl; simp only [assign, exec, execOne.eq_def]
  | succ f =>
    rw [write, write]
    cases up : s.set? k (.i64 v) with
    | none => exact .inl rfl
    | some u =>
      have read := read_set (i := k) up
      rw [ite_eq_left rfl] at read
      exact rest (f+1) m st u env read

/-- Expose a nonzero divisor assignment and discharge its zero test. -/
def expose : Rule
  | .localGet x, .constI64 v :: .localSet k :: .localSet j :: .localGet t :: .eqzI64 ::
      .iff 0 r z body [] rt :: tail =>
    if h : t = k ∧ k ≠ x ∧ j ≠ k ∧ v ≠ 0 then
      ⟨assign k v (.localGet x :: .localSet j :: .block 0 r body [] rt :: tail), by
        obtain ⟨rfl, a, c, d⟩ := h
        exact (commute a _).trans (nonzero d c x z body tail r rt)⟩
    else ⟨_, SameCode.refl _⟩
  | _, _ => ⟨_, SameCode.refl _⟩

def hoist : Rule
  | .block 0 0 [.loop 0 0 (.localGet i :: .localGet b :: .geUI64 :: .br_if 1 ::
      .constI64 v :: .localSet k :: r) [] []] [] [], tail =>
    if h : k ≠ i ∧ k ≠ b then
      match Stable.check k r with
      | some ro => ⟨_, move (v := v) h.1 h.2 ro.down tail⟩
      | none => ⟨_, SameCode.refl _⟩
    else ⟨_, SameCode.refl _⟩
  | _, _ => ⟨_, SameCode.refl _⟩

def liftInvariants := Rewrite.thenDo (walk expose) (walk hoist)

end LeanExe.Optimization.Motion
