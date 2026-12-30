module

public import LeanExe.Optimization.Interval

@[expose] public section

/-! Forward facts for a prefix of the operand stack and the local frame.
A missing fact carries no type or existence assumption. -/

namespace LeanExe.Optimization.Interval

open Wasm

abbrev Fact := Option Range
abbrev Frame := List (Nat × Fact)

structure State where
  stack : List Fact := []
  slots : Frame := []

def head (xs : List Fact) := xs.head?.join

def Bound : Fact → Option Value → Prop
  | none, _ => True
  | some r, v => ∃ x, v = some (.i64 x) ∧ Contains r x

def Stack : List Fact → List Value → Prop
  | [], _ => True
  | _ :: _, [] => False
  | r :: rs, v :: vs => Bound r (some v) ∧ Stack rs vs

def get (slots : Frame) (i : Nat) : Fact := (slots.lookup i).join

def Slots (slots : Frame) (s : Locals) : Prop := ∀ i, Bound (get slots i) (s.get i)

def Fits (a : State) (s : Locals) : Prop := Slots a.slots s ∧ Stack a.stack s.values

theorem empty (s : Locals) : Fits {} s := ⟨fun _ => trivial, trivial⟩

variable {a : State} {s t : Locals} {v : Value} {vs : List Value} {rs : List Fact}

theorem pop (ok : Stack rs (v :: vs)) : Bound (head rs) (some v) ∧ Stack rs.tail vs := by
  cases rs with
  | nil => exact ⟨trivial, trivial⟩
  | cons => exact ok

theorem ofWord {r : Fact} {x : UInt64} (h : Bound r (some (.i64 x))) :
    Contains (r.getD top) x := by
  cases r with
  | none => exact full _
  | some r =>
    obtain ⟨y, eq, good⟩ := h
    cases eq
    exact good

theorem assign {k : Nat} (ok : Fits a s) (values : s.values = v :: vs)
    (up : s.set? k v = some t) : Slots ((k, head a.stack) :: a.slots) t := by
  intro i
  rw [Stable.read_set up]
  by_cases h : k = i
  · subst i
    simp only [get, List.lookup_cons_self, Option.join, ite_true]
    exact (pop (values ▸ ok.2 : Stack a.stack (v :: vs))).1
  · simp only [get, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm h), ite_eq_right h]
    exact ok.1 i

/-- A transfer constrains only the successful successor of this instruction. -/
def Transfer (a : State) (op : Instruction) (b : State) : Prop :=
  ∀ (f : Nat) (m : Module) {σ : Type} (st : Store σ) (s : Locals) (env : HostEnv σ)
    st' t, Fits a s → execOne f m st s op env = .Fallthrough st' t → Fits b t

theorem literal (a : State) (c : UInt64) :
    Transfer a (.constI64 c) {a with stack := some (point c) :: a.stack} := by
  intro f m σ st s env st' t ok e
  cases f <;> simp only [execOne.eq_def] at e <;> cases e
  exact ⟨ok.1, ⟨c,rfl,exactValue c⟩, ok.2⟩

theorem read (a : State) (i : Nat) :
    Transfer a (.localGet i) {a with stack := get a.slots i :: a.stack} := by
  intro f m σ st s env st' t ok e
  cases f <;> simp only [execOne.eq_def] at e
  · contradiction
  split at e <;> try contradiction
  rename_i v h
  cases e
  exact ⟨ok.1, h ▸ ok.1 i, ok.2⟩

theorem write (a : State) (i : Nat) :
    Transfer a (.localSet i) ⟨a.stack.tail, (i, head a.stack) :: a.slots⟩ := by
  intro f m σ st s env st' t ok e
  cases f <;> simp only [execOne.eq_def] at e
  · contradiction
  split at e <;> try contradiction
  split at e <;> try contradiction
  rename_i v vs values _ t' up
  cases e
  exact ⟨assign (t := t') ok values up, (pop (values ▸ ok.2 : Stack a.stack (v :: vs))).2⟩

theorem tee (a : State) (i : Nat) :
    Transfer a (.localTee i) ⟨a.stack, (i, head a.stack) :: a.slots⟩ := by
  intro f m σ st s env st' t ok e
  cases f <;> simp only [execOne.eq_def] at e
  · contradiction
  split at e <;> try contradiction
  split at e <;> try contradiction
  rename_i v vs values _ t' up
  cases e
  exact ⟨assign ok values up, (Stable.stack_set up).symm ▸ ok.2⟩

theorem extend (a : State) :
    Transfer a .extendUI32 {a with stack := some word :: a.stack.tail} := by
  intro f m σ st s env st' t ok e
  cases f <;> simp only [execOne.eq_def] at e
  · contradiction
  split at e <;> try contradiction
  rename_i x vs values
  cases e
  exact ⟨ok.1, ⟨_, rfl, extended x⟩, (pop (values ▸ ok.2 : Stack a.stack (.i32 x :: vs))).2⟩

def binary (a : State) (op : Range → Range → Range) : State :=
  {a with stack := some (op ((head a.stack.tail).getD top) ((head a.stack).getD top)) ::
    a.stack.tail.tail}

theorem binaryResult (op : Range → Range → Range) {x y z : UInt64}
    (ok : Fits a s) (values : s.values = .i64 y :: .i64 x :: vs)
    (rule : ∀ {r q}, Contains r x → Contains q y → Contains (op r q) z) :
    Fits (binary a op) {s with values := .i64 z :: vs} := by
  have valid := ok.2
  rw [values] at valid
  obtain ⟨right, rest⟩ := pop valid
  obtain ⟨left, tail⟩ := pop rest
  exact ⟨ok.1, ⟨z,rfl,rule (ofWord left) (ofWord right)⟩, tail⟩

macro "transfer_binary " lemma:ident : tactic => `(tactic|
  (intro f m σ st s env st' t ok e
   cases f <;> simp only [execOne.eq_def] at e
   · contradiction
   split at e <;> try contradiction
   rename_i y x vs values
   first
   | (cases e; exact binaryResult _ ok values (fun u v => $lemma u v))
   | (split at e <;> try contradiction
      rename_i nz
      cases e
      exact binaryResult _ ok values (fun u v => $lemma u v nz))))

theorem clearStack {op : Instruction} (a : State) (h : ∀ i, Stable.Op i op) :
    Transfer a op {a with stack := []} := by
  intro f m σ st s env st' t ok e
  refine ⟨?_, trivial⟩
  intro i
  have keep := h i f m st s env
  rw [e] at keep
  change t.get i = s.get i at keep
  rw [keep]
  exact ok.1 i

def step (a : State) : (op : Instruction) → { b : State // Transfer a op b }
  | .constI64 c => ⟨_, literal a c⟩
  | .localGet i => ⟨_, read a i⟩
  | .localSet i => ⟨_, write a i⟩
  | .localTee i => ⟨_, tee a i⟩
  | .extendUI32 => ⟨_, extend a⟩
  | .addI64 => ⟨binary a plus, by transfer_binary add⟩
  | .subI64 => ⟨binary a minus, by transfer_binary sub⟩
  | .mulI64 => ⟨binary a times, by transfer_binary mul⟩
  | .andI64 => ⟨binary a mask, by transfer_binary band⟩
  | .divUI64 => ⟨binary a quotient, by transfer_binary div⟩
  | .remUI64 => ⟨binary a residue, by transfer_binary rem⟩
  | .call _ => ⟨_, clearStack a (by intro i; stable_plain)⟩
  | _ => ⟨{}, by intro f m σ st s env st' t ok e; exact empty _⟩

end LeanExe.Optimization.Interval
