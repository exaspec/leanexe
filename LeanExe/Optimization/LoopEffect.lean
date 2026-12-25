module

public import LeanExe.Optimization.Bucket

@[expose] public section

/-! Track the saved source length through a loop containing a writing
call. The analysis returns the span required by the loop-entry guard. -/

namespace LeanExe.Optimization.Alias

open Wasm ArrayRange Stable Under

variable {m : Module} {ptr bound dst id arg : Nat} {p q : Program} {n : UInt64}

def Good (ptr bound dst : Nat) (n : UInt64) (mem : Mem) (s : Locals) : Prop :=
  ∃ x d, s.get ptr = some (.i64 x) ∧ s.get dst = some (.i64 d) ∧
    s.get bound = some (.i64 (length mem x)) ∧
    ¬ (address x).toNat + (0 : UInt32).toNat + 8 > mem.pages * 65536 ∧ Separate n x d

theorem move {s u : Locals} {mem : Mem} (h : Good ptr bound dst n mem s)
    (a : u.get ptr = s.get ptr) (b : u.get bound = s.get bound) (c : u.get dst = s.get dst) :
    Good ptr bound dst n mem u := by
  obtain ⟨x,d,hx,hd,hb,ok,sep⟩ := h
  exact ⟨_,_,a.trans hx,c.trans hd,b.trans hb,ok,sep⟩

def Keeps (m : Module) (ptr bound dst : Nat) (n : UInt64) (p : Program) : Prop :=
  ∀ f {σ : Type} (st : Store σ) s env t u, Good ptr bound dst n st.mem s →
    exec f m st s p env = .Break 0 t u → Good ptr bound dst n t.mem u

theorem plain (ro : ReadOnly.Code m p)
    (a : Code ptr p) (b : Code bound p) (c : Code dst p) :
    Keeps m ptr bound dst n p := by
  intro f σ st s env t u inv e
  have mem := ro f st s env
  have base := a f m st s env
  have len := b f m st s env
  have dest := c f m st s env
  rw [e] at mem base len dest
  change t = st at mem
  subst t
  exact move inv base len dest

theorem step {op : Instruction} (ro : ReadOnly.Op m op)
    (a : Op ptr op) (b : Op bound op) (c : Op dst op) (h : Keeps m ptr bound dst n p) :
    Keeps m ptr bound dst n (op :: p) := by
  intro f σ st s env t u inv e
  have mem := ro f st s env
  have base := a f m st s env
  have len := b f m st s env
  have dest := c f m st s env
  simp only [exec] at e
  cases r : execOne f m st s op env <;> rw [r] at e mem base len dest <;> try contradiction
  case Fallthrough t' v =>
    change t' = st at mem
    subst t'
    exact h f st v env t u (move inv base len dest) e
  case Break k t' v =>
    change t' = st at mem
    subst t'
    cases e
    exact move inv base len dest

theorem sameSlot {s v u : Locals} {x : Value} {k : Nat} (old : s.get k = some x)
    (slots : ∀ j, v.get j = s.get j) (set : v.set? k x = some u) (i : Nat) :
    u.get i = s.get i := by
  rw [read_set set, slots]
  split
  · subst i; exact old.symm
  · rfl

theorem update (sum : Summary m id n) (h : Keeps m ptr bound dst n p) :
    Keeps m ptr bound dst n
      (.localGet dst :: .localGet arg :: .call id :: .localSet dst :: p) := by
  intro f σ st s env t u inv e
  obtain ⟨x,d,hx,hd,hb,ok,sep⟩ := inv
  cases f with
  | zero => simp only [exec, execOne.eq_def] at e; contradiction
  | succ f =>
    cases ha : s.get arg with
    | none => simp only [exec, execOne.eq_def, get_stack, hd, ha] at e; contradiction
    | some a =>
      simp only [exec, execOne.eq_def, get_stack, hd, ha] at e
      cases r : run f m id st (a :: .i64 d :: s.values) env <;> rw [r] at e <;> try contradiction
      case Success vs w =>
        obtain ⟨⟨rest,rfl⟩,pages,len⟩ := sum f st env x d _ _ _ _ sep r
        dsimp only at e
        let init := {s with values := .i64 d :: rest}
        cases set : init.set? dst (.i64 d) with
        | none => unfold init at set; rw [set] at e; contradiction
        | some v =>
          have same := sameSlot (v := init) hd (fun _ => rfl) set
          unfold init at set
          rw [set] at e
          apply h (f+1) w _ env t u _ e
          rw [pages] at ok
          rw [len] at hb
          exact ⟨_,_,(same ptr).trans hx,(same dst).trans hd,(same bound).trans hb,ok,sep⟩

def effect (m : Module) (ptr bound dst : Nat) :
    (p : Program) → Option {n : UInt64 // Keeps m ptr bound dst n p}
  | [] => none
  | .localGet d :: .localGet a :: .call id :: .localSet e :: tail =>
    if eq : d = dst ∧ e = dst then do
      let s ← infer m id
      let ro ← ReadOnly.check m tail
      let x ← Stable.check ptr tail
      let y ← Stable.check bound tail
      let z ← Stable.check dst tail
      return ⟨s.val, by
        obtain ⟨rfl,rfl⟩ := eq
        exact update s.property (plain ro.down x.down y.down z.down)⟩
    else none
  | op :: tail => do
    let ro ← ReadOnly.checkOp m 12 op
    let a ← Stable.checkOp ptr 8 op
    let b ← Stable.checkOp bound 8 op
    let c ← Stable.checkOp dst 8 op
    let s ← effect m ptr bound dst tail
    return ⟨s.val, step ro.down a.down b.down c.down s.property⟩

theorem version (body : WithMemory m (Fact Eq ptr bound) p q)
    (safe : Keeps m ptr bound dst n p) (tail : Program) :
    WithMemory m (Good ptr bound dst n) (.block 0 0 [.loop 0 0 p] :: tail)
      (.block 0 0 [.loop 0 0 q] :: tail) := by
  apply restart
  · intro f σ st s env h
    obtain ⟨x,d,hx,_,hb,ok,_⟩ := h
    exact body f st s env ⟨_,_,hx,hb,ok,rfl⟩
  · intro f σ st s env t u vs inv e
    exact move (safe f st s env t u inv e) rfl rfl rfl

end LeanExe.Optimization.Alias
