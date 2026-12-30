module

public import LeanExe.Optimization.Range

@[expose] public section

/-! Guarded loop-invariant code motion. Put the first test in a block
before the loop. A zero-trip loop still skips the invariant write, and
the preheader executes at the original body depth. -/

namespace LeanExe.Optimization.Motion

open Wasm Stable Bounds

variable {σ : Type} {i b k : Nat} {v : UInt64} {r : Program}

def gate (x y : Option Value) : Except String Bool :=
  match x, y with
  | none, _ | _, none => .error "localGet index out of bounds"
  | some (.i64 a), some (.i64 c) => .ok (decide (a ≥ c))
  | _, _ => .error "geUI64: ill-shaped operand stack"

theorem guarded (f : Nat) (m : Module) (st : Store σ) (s : Locals) (env : HostEnv σ)
    (i b : Nat) (r : Program) :
    exec (f+1) m st s (header i b r) env =
      match gate (s.get i) (s.get b) with
      | .error err => .Invalid err
      | .ok true => .Break 1 st s
      | .ok false => exec (f+1) m st s r env := by
  cases hx : s.get i with
  | none => simp only [header, exec, execOne.eq_def, hx, gate]
  | some x =>
    cases hy : s.get b with
    | none => simp only [header, exec, execOne.eq_def, hx, get_stack, hy, gate]
    | some y =>
      simp only [header, exec, execOne.eq_def, hx, get_stack, hy]
      cases y <;> cases x <;> try rfl
      rename_i a c
      by_cases h : c ≥ a <;> simp only [gate, h, ↓reduceIte, decide_true, decide_false] <;> rfl

def assign (k : Nat) (v : UInt64) (p : Program) : Program :=
  .constI64 v :: .localSet k :: p

theorem write (f : Nat) (m : Module) (st : Store σ) (s : Locals) (env : HostEnv σ)
    (k : Nat) (v : UInt64) (p : Program) :
    exec (f+1) m st s (assign k v p) env =
      match s.set? k (.i64 v) with
      | none => .Invalid "localSet index out of bounds"
      | some t => exec (f+1) m st t p env := by
  by_cases hp : k < s.params.length <;> by_cases hl : k < s.params.length + s.locals.length <;>
    simp only [assign, exec, execOne.eq_def, Locals.set?, hp, hl, ↓reduceIte]

theorem idem {s : Locals} (h : s.get k = some (.i64 v)) : s.set? k (.i64 v) = some s := by
  unfold Locals.get at h
  unfold Locals.set?
  split at h
  · rename_i lt
    rw [ite_eq_left lt, ← (List.getElem?_eq_some_iff.mp h).choose_spec, List.set_getElem_self]
  · rename_i miss
    rw [ite_eq_right miss]
    split at h
    · rename_i lt
      rw [ite_eq_left lt, ← (List.getElem?_eq_some_iff.mp h).choose_spec, List.set_getElem_self]
    · contradiction

theorem restart (ro : Code k r) (m : Module) (env : HostEnv σ)
    (f : Nat) (st : Store σ) (s : Locals) (known : s.get k = some (.i64 v)) :
    execOne f m st s (.loop 0 0 (header i b (assign k v r))) env =
    execOne f m st s (.loop 0 0 (header i b r)) env := by
  induction f generalizing st s with
  | zero => simp only [execOne.eq_def]
  | succ f ih =>
    rw [execOne_loop_succ, execOne_loop_succ f m st s env 0 0 (header i b r)]
    cases f with
    | zero => simp only [header, exec, execOne.eq_def]
    | succ f =>
      rw [guarded, guarded, write, idem known]
      cases gate (s.get i) (s.get b) with
      | error => rfl
      | ok exit =>
        cases exit with
        | true => rfl
        | false =>
          simp only [List.drop_zero, List.take_zero, List.nil_append]
          have stable := ro (f+1) m st s env
          cases e : exec (f+1) m st s r env with
          | Break n st' t =>
            cases n with
            | succ => rfl
            | zero =>
              rw [e] at stable
              exact ih st' {t with values := s.values} (Eq.trans (show t.get k = s.get k from stable) known)
          | _ => rfl

def pre (i b k : Nat) (v : UInt64) :=
  Instruction.block 0 0 (header i b (assign k v []))

theorem move (ni : k ≠ i) (nb : k ≠ b) (ro : Code k r) (tail : Program) :
    SameCode (.block 0 0 [.loop 0 0 (header i b (assign k v r))] :: tail)
      (.block 0 0 [pre i b k v, .loop 0 0 (header i b r)] :: tail) := by
  intro f m σ st s env
  apply Or.inl
  match f with
  | 0 | 1 | 2 => simp only [exec, pre, header, execOne.eq_def]
  | f+3 =>
    simp only [exec, pre,
      execOne.eq_def (inst := .block 0 0 [.loop 0 0 (header i b (assign k v r))]),
      execOne.eq_def (inst := .block 0 0 [.block 0 0 (header i b (assign k v [])), .loop 0 0 (header i b r)]),
      execOne.eq_def (inst := .block 0 0 (header i b (assign k v []))),
      execOne_loop_succ (f+1) m st s env 0 0 (header i b (assign k v r)),
      guarded, write, List.drop_zero, List.take_zero, List.nil_append]
    cases e : gate (s.get i) (s.get b) with
    | error => rfl
    | ok exit =>
      cases exit with
      | true => rfl
      | false =>
        cases upd : s.set? k (.i64 v) with
        | none => rfl
        | some t =>
          have a := read_set (i := i) upd
          have c := read_set (i := b) upd
          have known := read_set (i := k) upd
          have stack := stack_set upd
          simp only [ite_eq_right ni, ite_eq_right nb, ↓reduceIte] at a c known
          simp only [← stack]
          rw [← restart (i := i) (b := b) ro m env (f+2) st t known,
            execOne_loop_succ (f+1) m st t env 0 0 (header i b (assign k v r))]
          simp only [guarded, a, c, e, write, idem known, List.drop_zero,
            List.take_zero, List.nil_append]

end LeanExe.Optimization.Motion
