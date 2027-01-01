module

public import TestSupport.Numerical.Flat
public import LeanExe.Optimization.Motion

@[expose] public section

open Wasm LeanExe.ProofKit LeanExe.Optimization

namespace Performance.Depth

variable {a : Facts} {i j k : Nat} {y : UInt64} {p : Program}

theorem copy {x : UInt64} (src dst : Nat) (known : (src,x) ∈ a)
    (free : writable a dst = true) :
    Covers 1 a ((dst,x) :: a) [.localGet src, .localSet dst] := by
  rintro (_|f) hf m st l env pre
  · omega
  have read : l.get src = some (.i64 x) := pre _ known
  simp only [exec, execOne.eq_def, read]
  cases eq : ({l with values := .i64 x :: l.values} : Locals).set? dst (.i64 x) with
  | none => trivial
  | some post =>
    have kept := (pre.push (.i64 x :: l.values)).write free eq
    have wrote := Stable.read_set (i := dst) eq
    rw [ite_eq_left rfl] at wrote
    have result : Holds ((dst,x) :: a) post := Holds.cons.mpr ⟨wrote, kept⟩
    exact result

def increment (i : Nat) : Program :=
  [.localGet i, .constI64 1, .addI64, .localSet i, .br 0]

def iteration (i j : Nat) (p : Program) := Bounds.header i j (p ++ increment i)

def counted (i j : Nat) (p : Program) :=
  Motion.assign i 0 [.block 0 0 [.loop 0 0 (iteration i j p)]]

def Exit (a : Facts) : Continuation Unit → Prop
  | .Break 0 _ l => Holds a l
  | .Trap .. | .Invalid .. => True
  | _ => False

theorem bump (f : Nat) (m : Module) (st : Store Unit) (l : Locals)
    (env : HostEnv Unit) (x : UInt64) (read : l.get i = some (.i64 x)) :
    exec (f+1) m st l (increment i) env =
      exec (f+1) m st l (Motion.assign i (x+1) [.br 0]) env := by
  simp only [increment, Motion.assign, exec, execOne.eq_def, read]

theorem repeatBound (fresh : writable a i = true) (bound : (j,y) ∈ a)
    (body : ∀ x, Covers k ((i,x)::a) ((i,x)::a) p)
    (m : Module) (env : HostEnv Unit) (f : Nat) :
    ∀ (st : Store Unit) (l : Locals) (x : UInt64), k + (y.toNat - x.toNat) + 2 ≤ f →
      Holds ((i,x) :: a) l →
      Exit a (execOne f m st l (.loop 0 0 (iteration i j p)) env) := by
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro st l x enough pre
    obtain ⟨read, kept⟩ := Holds.cons.mp pre
    have last : l.get j = some (.i64 y) := kept _ bound
    cases f with
    | zero => omega
    | succ d =>
      rw [execOne_loop_succ, iteration, Motion.guarded]
      by_cases ge : x ≥ y
      · simp only [Motion.gate, read, last, ge, decide_true]
        exact kept
      simp only [Motion.gate, read, last, ge, decide_false]
      have good := body x (d+1) (by omega) m st l env pre
      rw [exec_append_match]
      cases e : exec (d+1) m st l p env <;> rw [e] at good <;>
        try first | exact good | exact False.elim good
      case Fallthrough st' l' =>
        obtain ⟨atIndex, saved⟩ := Holds.cons.mp good
        dsimp only
        rw [bump _ _ _ _ _ _ atIndex, Motion.write]
        cases wr : l'.set? i (.i64 (x+1)) with
        | none => trivial
        | some t =>
          have after : Holds ((i,x+1)::a) t :=
            Holds.cons.mpr ⟨(Stable.read_set wr).trans (ite_eq_left rfl), saved.write fresh wr⟩
          have lt := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ge)
          have small := UInt64.toNat_lt y
          have inc : (x+1).toNat = x.toNat + 1 := by
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
          simp only [exec, execOne.eq_def (inst := .br 0)]
          exact ih st' _ (x+1) (by omega) (after.push _)

theorem loopBound (fresh : writable a i = true) (bound : (j,y) ∈ a)
    (body : ∀ x, Covers k ((i,x)::a) ((i,x)::a) p) :
    Covers (k + y.toNat + 3) a a (counted i j p) := by
  rintro (_|f) hf m st l env pre
  · omega
  rw [counted, Motion.write]
  cases write : l.set? i (.i64 0) with
  | none => trivial
  | some t =>
    have first : Holds ((i,0) :: a) t :=
      Holds.cons.mpr ⟨(Stable.read_set write).trans (ite_eq_left rfl), pre.write fresh write⟩
    have ends := repeatBound fresh bound body m env f st t 0 (by omega) first
    simp only [exec_cons, execOne_block]
    cases e : execOne f m st t (.loop 0 0 (iteration i j p)) env <;> rw [e] at ends <;>
      try first | exact ends | exact False.elim ends
    case Break idx st' t' =>
      cases idx <;> first | exact False.elim ends | (simp only [blockResult, exec_nil]; exact ends)

#print axioms loopBound

end Performance.Depth
