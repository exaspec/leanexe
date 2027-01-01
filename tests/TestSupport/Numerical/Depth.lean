module

public import LeanExe.Optimization.Stable
public import LeanExe.ProofKit.Exec
public import LeanExe.ProofKit.Sequencing

@[expose] public section

open Wasm LeanExe.Optimization LeanExe.ProofKit

namespace Performance.Depth

abbrev Facts := List (Nat × UInt64)

def Holds (a : Facts) (l : Locals) : Prop :=
  ∀ x ∈ a, l.get x.1 = some (.i64 x.2)

def Done (a : Facts) : Continuation Unit → Prop
  | .Fallthrough _ l => Holds a l
  | .Trap .. | .Invalid .. => True
  | _ => False

/-- At depth n the program terminates, fails, or traps.  Only normal completion
    requires the given local bindings.  The entry theorem determines the result. -/
def Covers (n : Nat) (a b : Facts) (p : Program) : Prop :=
  ∀ (f : Nat), n ≤ f → ∀ (m : Module) (st : Store Unit) (l : Locals) (env : HostEnv Unit),
    Holds a l → Done b (exec f m st l p env)

def Step (n : Nat) (a : Facts) (op : Instruction) : Prop :=
  ∀ (f : Nat), n ≤ f → ∀ (m : Module) (st : Store Unit) (l : Locals) (env : HostEnv Unit),
    Holds a l → Done a (execOne f m st l op env)

variable {n k : Nat} {p q : Program} {a b c : Facts}

theorem Holds.push {s : Locals} (h : Holds a s) (vs : List Value) :
    Holds a {s with values := vs} := h

theorem Holds.cons {s : Locals} {i : Nat} {x : UInt64} :
    Holds ((i,x) :: a) s ↔ s.get i = some (.i64 x) ∧ Holds a s := by
  simp [Holds]

theorem Holds.weaken {s : Locals} (h : Holds (a ++ b) s) : Holds b s :=
  fun x hx => h x (List.mem_append_right _ hx)

def writable (a : Facts) (i : Nat) : Bool := a.all (fun x => x.1 != i)

theorem Holds.write {s t : Locals} {i : Nat} {v : Value} (h : Holds a s)
    (fresh : writable a i = true) (eq : s.set? i v = some t) : Holds a t := by
  intro x hx
  have ne : i ≠ x.1 := Ne.symm (bne_iff_ne.mp (List.all_eq_true.mp fresh x hx))
  rw [Stable.read_set eq, ite_eq_right ne]
  exact h x hx

theorem Covers.more (h : Covers n a b p) (ge : n ≤ k) : Covers k a b p :=
  fun f hf => h f (Nat.le_trans ge hf)

theorem Covers.relax (h : Covers n a b p) (after : ∀ s, Holds b s → Holds c s) :
    Covers n a c p := by
  intro f hf m st l env pre
  have good := h f hf m st l env pre
  cases e : exec f m st l p env <;> rw [e] at good <;> first | exact good | exact after _ good

theorem Covers.seq (h : Covers n a b p) (next : Covers n b c q) :
    Covers n a c (p ++ q) := by
  intro f hf m st l env pre
  have good := h f hf m st l env pre
  rw [exec_append_match]
  cases e : exec f m st l p env <;> rw [e] at good <;>
    first | exact good | exact next f hf m _ _ env good

theorem empty (a : Facts) (n : Nat) : Covers n a a [] := by
  intro f _ m st l env pre
  rw [exec_nil]
  exact pre

theorem Step.cons {op : Instruction} (h : Step n a op) (next : Covers n a b p) :
    Covers n a b (op :: p) := by
  intro f hf m st l env pre
  have good := h f hf m st l env pre
  rw [exec_cons]
  cases e : execOne f m st l op env <;> rw [e] at good <;>
    first | exact good | exact next f hf m _ _ env good

theorem doneBlock {r : Continuation Unit} (h : Done a r) (ra : Nat) (vs : List Value) :
    Done a (blockResult ra vs r) := by
  cases r <;> first | exact h | exact False.elim h

theorem branch (yes : Covers n a a p) (no : Covers n a a q)
    (pa ra : Nat) (pt rt : List ValueType) : Step (n+1) a (.iff pa ra p q pt rt) := by
  rintro (_|f) hf m st l env pre
  · omega
  simp only [execOne.eq_def]
  split
  next _ x vs _ =>
    have body : Covers n a a (if x ≠ 0 then p else q) := by split <;> assumption
    have good := body f (by omega) m st _ env (pre.push vs)
    cases e : exec f m st { l with values := vs } (if x ≠ 0 then p else q) env <;>
      rw [e] at good <;> first | exact good | exact False.elim good
  next => trivial

theorem block (body : Covers n a a p) (pa ra : Nat) (pt rt : List ValueType) :
    Step (n+1) a (.block pa ra p pt rt) := by
  rintro (_|f) hf m st l env pre
  · omega
  rw [execOne_block]
  exact doneBlock (body f (by omega) m st l env pre) _ _

theorem assign {i : Nat} (fresh : writable a i = true) (n : Nat) :
    Step (n+1) a (.localSet i) ∧ Step (n+1) a (.localTee i) := by
  constructor <;> rintro (_|f) hf m st l env pre <;> try omega
  all_goals
    simp only [execOne.eq_def]
    repeat' split
    all_goals first | trivial | (rename_i ok; have kept := pre.write fresh ok; exact kept)

end Performance.Depth
