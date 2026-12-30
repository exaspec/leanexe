module

public import LeanExe.Optimization.LoopEffect

@[expose] public section

/-! Replace the outer block of an eligible loop by an if at the same
control depth. Run the original loop if initialization changed the
saved length or if the write region might overlap the source header. -/

namespace LeanExe.Optimization.Alias

open Wasm ArrayRange Under Stable Bounds

variable {m : Module} {ptr bound dst : Nat} {p q : Program} {n : UInt64}

/-- The first successful read establishes validity. Only the entry
guard below establishes equality again after initialization. -/
def Ready (ptr bound dst : Nat) (mem : Mem) (s : Locals) : Prop :=
  Fact (fun _ _ => True) ptr bound mem s ∧ ∃ d, s.get dst = some (.i64 d)

def dispatch (ptr bound dst : Nat) (n : UInt64) (slow fast tail : Program) : Program :=
  .localGet ptr :: .wrapI64 :: .load64 0 :: .localGet bound :: .eqI64 ::
  .localGet ptr :: .localGet dst :: .subI64 :: .wrapI64 :: .const (span n) ::
  .geU :: .and :: .iff 0 0 fast slow :: tail

theorem delta (x d : UInt64) : address (x - d) = address x - address d := by
  unfold address
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt64.toNat_sub]
  have := d.toNat_lt
  omega

theorem choose {σ : Type} (f : Nat) (m : Module) (st : Store σ) (s : Locals) (env : HostEnv σ)
    (ptr bound dst : Nat) (n : UInt64) (p q tail : Program) (x y d : UInt64)
    (hx : s.get ptr = some (.i64 x)) (hy : s.get bound = some (.i64 y))
    (hd : s.get dst = some (.i64 d))
    (ok : ¬ (address x).toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536) :
    exec (f+1) m st s (dispatch ptr bound dst n p q tail) env =
      exec (f+1) m st s (.block 0 0 (if length st.mem x = y ∧ span n ≤ address x - address d then q else p)
        :: tail) env := by
  unfold address at ok
  simp only [dispatch, exec, execOne.eq_def, get_stack, hx,hy,hd,ite_eq_right ok]
  have sub := delta x d
  unfold address at sub
  rw [sub]
  unfold length address
  by_cases h : st.mem.read64 (UInt32.ofNat (x.toNat % 2^32) + 0) = y <;>
    by_cases sep : span n ≤ UInt32.ofNat (x.toNat % 2^32) - UInt32.ofNat (d.toNat % 2^32) <;>
    simp only [h,sep,↓reduceIte, true_and, false_and] <;> rfl

theorem guardLoop (body : WithMemory m (Fact Eq ptr bound) p q)
    (safe : Keeps m ptr bound dst n p) (tail : Program) :
    WithMemory m (Ready ptr bound dst) (.block 0 0 [.loop 0 0 p] :: tail)
      (dispatch ptr bound dst n [.loop 0 0 p] [.loop 0 0 q] tail) := by
  intro f σ st s env inv
  obtain ⟨⟨x,y,hx,hy,ok,_⟩,d,hd⟩ := inv
  cases f with
  | zero => apply Or.inl; simp only [dispatch, exec, execOne.eq_def]
  | succ f =>
    rw [choose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy hd ok]
    split
    next h =>
      exact version body safe tail (f+1) st s env ⟨x,d,hx,hd,hy.trans (by rw [h.1]),ok,h.2⟩
    next => exact .inl rfl

theorem across {op : Instruction} (pages : ReadOnly.Op m op .pages)
    (a : Op ptr op) (b : Op bound op) (c : Op dst op)
    (h : WithMemory m (Ready ptr bound dst) p q) :
    WithMemory m (Ready ptr bound dst) (op :: p) (op :: q) := by
  intro f σ st s env inv
  simp only [exec]
  cases e : execOne f m st s op env with
  | Fallthrough t u =>
    have mem := pages f st s env
    have base := a f m st s env
    have len := b f m st s env
    have dest := c f m st s env
    rw [e] at mem base len dest
    change st.mem.pages ≤ t.mem.pages at mem
    change u.get dst = s.get dst at dest
    obtain ⟨fact,d,hd⟩ := inv
    obtain ⟨x,y,hx,hy,safe,_⟩ := carry (t := u) fact base len
    exact h f t u env ⟨⟨_,_,hx,hy,
      fun fail => safe (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ mem) fail),trivial⟩,d,dest.trans hd⟩
  | _ => exact .inl rfl

theorem capture (a : dst ≠ ptr) (b : dst ≠ bound)
    (h : WithMemory m (Ready ptr bound dst) p q) :
    WithMemory m (Ready ptr bound bound) (.localTee dst :: .wrapI64 :: p)
      (.localTee dst :: .wrapI64 :: q) := by
  intro f σ st s env inv
  cases f with
  | zero => apply Or.inl; simp only [exec, execOne.eq_def]
  | succ f =>
    cases stack : s.values with
    | nil => apply Or.inl; simp only [exec, execOne.eq_def, stack]
    | cons v vs =>
      cases set : s.set? dst v with
      | none => apply Or.inl; simp only [exec, execOne.eq_def, stack,set]
      | some t =>
        have base := read_set (i := ptr) set
        have len := read_set (i := bound) set
        have dest := read_set (i := dst) set
        have ht := (stack_set set).trans stack
        simp only [ite_eq_right a,ite_eq_right b,ite_true] at base len dest
        cases v <;> simp only [exec, execOne.eq_def, stack,set,ht] <;> try exact .inl rfl
        exact h (f+1) st _ env ⟨carry (t := t) inv.1 base len,_,dest⟩

theorem selfAssign (h : WithMemory m (Ready ptr bound dst) p q) :
    WithMemory m (Ready ptr bound dst) (.localGet dst :: .localSet dst :: p)
      (.localGet dst :: .localSet dst :: q) := by
  intro f σ st s env inv
  obtain ⟨fact,d,hd⟩ := inv
  cases f with
  | zero => apply Or.inl; simp only [exec, execOne.eq_def]
  | succ f =>
    let init := {s with values := .i64 d :: s.values}
    cases set : init.set? dst (.i64 d) with
    | none => apply Or.inl; unfold init at set; simp only [exec,execOne.eq_def,hd,set]
    | some t =>
      have same := sameSlot (v := init) hd (fun _ => rfl) set
      unfold init at set
      simp only [exec,execOne.eq_def,hd,set]
      exact h (f+1) st _ env ⟨carry (t := t) fact (same ptr) (same bound),d,(same dst).trans hd⟩

abbrev Search (m : Module) (ptr bound dst : Nat) :=
  (p : Program) → Option {q : Program // WithMemory m (Ready ptr bound dst) p q}

def target (m : Module) (ptr bound dst : Nat) : Search m ptr bound dst
  | .block 0 0 [.loop 0 0 (.localGet i :: .localGet j :: .geUI64 :: .br_if 1 :: body)
      [] []] [] [] :: tail =>
    if eq : j = bound then do
      let out ← ArrayRange.seek (test m ptr i) body
      let h ← effect m ptr j dst (header i j body)
      return ⟨dispatch ptr j dst h.val [.loop 0 0 (header i j body)]
        [.loop 0 0 (header i j out.val)] tail, by
        subst bound
        exact guardLoop (enter out.property) h.property tail⟩
    else none
  | _ => none

def untilMatch (rule : Search m ptr bound dst) : Search m ptr bound dst
  | [] => none
  | .localGet d :: .localSet e :: tail =>
    if eq : d = dst ∧ e = dst then do
      let out ← untilMatch rule tail
      return ⟨.localGet d :: .localSet e :: out.val, by
        obtain ⟨rfl,rfl⟩ := eq
        exact selfAssign out.property⟩
    else none
  | op :: tail =>
    match rule (op :: tail) with
    | some out => some out
    | none => do
      let a ← Stable.inspect true ptr 8 op
      let b ← Stable.inspect true bound 8 op
      let c ← Stable.inspect true dst 8 op
      let pages ← ReadOnly.inspect .pages m 12 op
      let out ← untilMatch rule tail
      return ⟨op :: out.val, across pages.down a.down b.down c.down out.property⟩

def init (m : Module) (ptr bound : Nat) : Search m ptr bound bound
  | .localTee dst :: .wrapI64 :: tail =>
    if ne : dst ≠ ptr ∧ dst ≠ bound then do
      let out ← untilMatch (target m ptr bound dst) tail
      return ⟨_,capture ne.1 ne.2 out.property⟩
    else none
  | _ => none

def rule (m : Module) : Context.Rule m
  | .localGet ptr, .wrapI64 :: .load64 0 :: .localSet bound :: tail =>
    if ne : bound ≠ ptr then
      match untilMatch (init m ptr bound) tail with
      | some out => ⟨_, save ne (q := out.val) (by
          intro f σ st s env inv
          obtain ⟨x,y,hx,hy,ok,_⟩ := inv
          exact out.property f st s env ⟨⟨_,_,hx,hy,ok,trivial⟩,_,hy⟩)⟩
      | none => ⟨_, Context.refl _ _⟩
    else ⟨_, Context.refl _ _⟩
  | _, _ => ⟨_, Context.refl _ _⟩

def edit (m : Module) := Context.walk (rule m)
def eliminate := Context.pass edit

end LeanExe.Optimization.Alias
