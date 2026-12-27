module

public import LeanExe.Optimization.ReadOnly
public import LeanExe.Optimization.Range
public import LeanExe.Optimization.Context

@[expose] public section

/-! Relate a saved array length to the current memory, then use the loop
test to bound the index of a checked element read. The first header load
and the element load remain in the program. -/

namespace LeanExe.Optimization.ArrayRange

open Wasm Under Stable Bounds

variable {m : Module} {ptr bound i tmp : Nat} {p q : Program}

def address (x : UInt64) := UInt32.ofNat (x.toNat % 2^32)

def length (mem : Mem) (x : UInt64) := mem.read64 (address x + 0)

/-- A relation between two slots and the current header. An equality
at entry becomes a strict unsigned bound on the taken iteration. -/
def Fact (rel : UInt64 → UInt64 → Prop) (ptr slot : Nat) (mem : Mem) (s : Locals) : Prop :=
  ∃ x y, s.get ptr = some (.i64 x) ∧ s.get slot = some (.i64 y) ∧
    ¬ (address x).toNat + (0 : UInt32).toNat + 8 > mem.pages * 65536 ∧ rel y (length mem x)

theorem save (diff : bound ≠ ptr) (h : WithMemory m (Fact Eq ptr bound) p q) :
    Context.Same m (.localGet ptr :: .wrapI64 :: .load64 0 :: .localSet bound :: p)
      (.localGet ptr :: .wrapI64 :: .load64 0 :: .localSet bound :: q) := by
  intro f σ st s env
  cases f with
  | zero => apply Or.inl; simp only [exec, execOne.eq_def]
  | succ f =>
    cases hp : s.get ptr with
    | none => apply Or.inl; simp only [exec, execOne.eq_def, hp]
    | some v =>
      cases v <;> simp only [exec, execOne.eq_def, hp] <;> try exact .inl rfl
      rename_i x
      by_cases trap : (address x).toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536
      · unfold address at trap
        simp only [ite_eq_left trap]; exact .inl rfl
      · have safe := trap
        unfold address at trap
        simp only [ite_eq_right trap]
        let init := {s with values := .i64 (length st.mem x) :: s.values}
        cases up : init.set? bound (.i64 (length st.mem x)) with
        | some t =>
          have base := read_set (i := ptr) up
          have saved := read_set (i := bound) up
          simp only [init, ite_eq_right diff, ite_true, get_stack, hp] at base saved
          simp only [init, length, address] at up
          rw [up]
          exact h (f+1) st _ env ⟨_,_,base,saved,safe,rfl⟩
        | none =>
          simp only [init, length, address] at up
          rw [up]
          exact .inl rfl

theorem enter (h : WithMemory m (Fact (· < ·) ptr i) p q) :
    WithMemory m (Fact Eq ptr bound) (header i bound p) (header i bound q) := by
  intro f σ st s env inv
  obtain ⟨x,y,hx,hy,safe,rfl⟩ := inv
  cases f with
  | zero => apply Or.inl; simp only [header, exec, execOne.eq_def]
  | succ f =>
    cases hi : s.get i with
    | none => apply Or.inl; simp only [header, exec, execOne.eq_def, hi]
    | some v =>
      cases v <;> simp only [header, exec, execOne.eq_def, get_stack, hi, hy] <;> try exact .inl rfl
      rename_i j
      by_cases ge : j ≥ length st.mem x
      · simp only [ite_eq_left ge]; exact .inl rfl
      · simp only [ite_eq_right ge]
        exact h (f+1) st s env ⟨x,_,hx,hi,safe,UInt64.not_le.mp ge⟩

theorem remove (diff : tmp ≠ ptr) (tail : Program) :
    WithMemory m (Fact (· < ·) ptr i)
      (.localGet i :: .localTee tmp :: .localGet ptr :: .wrapI64 :: .load64 0 ::
        .ltUI64 :: .extendUI32 :: tail)
      (.localGet i :: .localSet tmp :: .constI64 1 :: tail) := by
  intro f σ st s env inv
  obtain ⟨x,y,hx,hy,safe,lt⟩ := inv
  cases f with
  | zero => apply Or.inl; simp only [exec, execOne.eq_def]
  | succ f =>
    let init : Locals := {s with values := .i64 y :: s.values}
    cases update : init.set? tmp (.i64 y) with
    | none =>
      simp only [exec, execOne.eq_def, hy, init] at *
      rw [update]
      exact .inr ⟨_,_,rfl,rfl⟩
    | some t =>
      have read := read_set (i := ptr) update
      have values := stack_set update
      simp only [init, get_stack, ite_eq_right diff, hx] at read values update
      unfold length address at lt
      unfold address at safe
      simp only [exec, execOne.eq_def, hy, update, read, values, safe, lt, ↓reduceIte]
      exact .inl rfl

variable {slot : Nat} {rel : UInt64 → UInt64 → Prop}

theorem carry {s t : Locals} {mem : Mem} (inv : Fact rel ptr slot mem s)
    (base : t.get ptr = s.get ptr) (same : t.get slot = s.get slot) :
    Fact rel ptr slot mem t := by
  obtain ⟨x,y,hx,hy,ok,test⟩ := inv
  exact ⟨x,y,base.trans hx,same.trans hy,ok,test⟩

theorem keep {op : Instruction} (ro : ReadOnly.Op m op)
    (base : Stable.Op ptr op) (same : Stable.Op slot op)
    (h : WithMemory m (Fact rel ptr slot) p q) :
    WithMemory m (Fact rel ptr slot) (op :: p) (op :: q) := by
  intro f σ st s env inv
  simp only [exec]
  cases e : execOne f m st s op env with
  | Fallthrough t u =>
    have mem := ro f st s env
    have a := base f m st s env
    have b := same f m st s env
    rw [e] at mem a b
    change t = st at mem
    subst t
    exact h f st u env (carry inv a b)
  | _ => exact .inl rfl

theorem repeatLoop (ro : ReadOnly.Code m p) (base : Code ptr p) (same : Code bound p)
    (h : WithMemory m (Fact Eq ptr bound) p q) (tail : Program) :
    WithMemory m (Fact Eq ptr bound) (.block 0 0 [.loop 0 0 p] :: tail)
      (.block 0 0 [.loop 0 0 q] :: tail) := by
  apply restart h
  intro f σ st s env t u vs inv e
  have mem := ro f st s env
  have a := base f m st s env
  have b := same f m st s env
  rw [e] at mem a b
  change t = st at mem
  subst t
  exact carry inv a b

abbrev Try (m : Module) (rel : UInt64 → UInt64 → Prop) (ptr slot : Nat) :=
  (p : Program) → Option {q : Program // WithMemory m (Fact rel ptr slot) p q}

structure Checks (m : Module) where
  readOnly : (op : Instruction) → Option (PLift (ReadOnly.Op m op)) := ReadOnly.checkOp m 12
  stable : (i : Nat) → (op : Instruction) → Option (PLift (Stable.Op i op)) :=
    fun i => Stable.checkOp i 8

def seekWith (checks : Checks m) (rule : Try m rel ptr slot) : Try m rel ptr slot
  | [] => none
  | op :: tail =>
    match rule (op :: tail) with
    | some out => some out
    | none => do
      let ro ← checks.readOnly op
      let a ← checks.stable ptr op
      let b ← checks.stable slot op
      let out ← seekWith checks rule tail
      return ⟨op :: out.val, keep ro.down a.down b.down out.property⟩

def seek (rule : Try m rel ptr slot) := seekWith {} rule

def test (m : Module) (ptr i : Nat) : Try m (· < ·) ptr i
  | .localGet j :: .localTee t :: .localGet x :: .wrapI64 :: .load64 0 ::
      .ltUI64 :: .extendUI32 :: tail =>
    if h : j = i ∧ x = ptr ∧ t ≠ ptr then
      some ⟨.localGet j :: .localSet t :: .constI64 1 :: tail, by
        obtain ⟨rfl,rfl,ne⟩ := h
        exact remove ne tail⟩
    else none
  | _ => none

def loop (m : Module) (ptr bound : Nat) (checks : Checks m := {}) : Try m Eq ptr bound
  | .block 0 0 [.loop 0 0 (.localGet i :: .localGet j :: .geUI64 :: .br_if 1 :: body)
      [] []] [] [] :: tail =>
    if h : j = bound then do
      let out ← seekWith checks (test m ptr i) body
      let ro ← ReadOnly.scan checks.readOnly (header i j body)
      let a ← Stable.scan ptr (checks.stable ptr) (header i j body)
      let b ← Stable.scan j (checks.stable j) (header i j body)
      return ⟨.block 0 0 [.loop 0 0 (header i j out.val)] :: tail, by
        subst bound
        exact repeatLoop ro.down a.down b.down (enter out.property) tail⟩
    else none
  | _ => none

def rule (m : Module) (checks : Checks m := {}) : Context.Rule m
  | .localGet ptr, .wrapI64 :: .load64 0 :: .localSet bound :: tail =>
    if ne : bound ≠ ptr then
      match seekWith checks (loop m ptr bound checks) tail with
      | some out => ⟨_, save ne out.property⟩
      | none => ⟨_, Context.refl _ _⟩
    else ⟨_, Context.refl _ _⟩
  | _, _ => ⟨_, Context.refl _ _⟩

def edit (m : Module) := Context.walk (rule m {})
def eliminate := Context.pass edit

end LeanExe.Optimization.ArrayRange
