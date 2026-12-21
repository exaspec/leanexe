module

public import DirectX86.CallSemantics

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm _root_.X86.Demo _root_.X86.User Dispatch

variable {α : Type}

def Related (P : Nat → Machine → Prop) (x : Machine) : Prop := ∃ k, P k x

def Segment (X : Setting) (host : Request α → Machine → (Machine → Prop) → Prop)
    (P : Nat → Machine → Prop) (k : Nat) (xs : List (Request α)) (x : Machine) : Prop :=
  (xs = [] ∧ ∃ i, i < k ∧ P i x) ∨ Instruction X x (Runs X host (Related P) xs)

def StepRule (m : Module) (im : Native.Image) (n : Nat) (X : Setting)
    (host : Request α → Machine → (Machine → Prop) → Prop)
    (R : Source α → Nat → Machine → Prop) : Prop :=
  ∀ {a b xs k x}, R a k x → a.charges.sum ≤ n → Move m im a xs b →
    b.charges.sum ≤ n → Segment X host (R b) k xs x

variable {m : Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {a b : Source α} {x : Machine} {i k n : Nat} {xs : List (Request α)}
    {host : Request α → Machine → (Machine → Prop) → Prop}
    {R : Source α → Nat → Machine → Prop}

variable {P : Nat → Machine → Prop}

theorem Segment.reaches {p : IntRegs → MachineView → Prop} (path : Reaches X p n x.a x.v)
    (decrease : 0 < n ∨ i < k)
    (post : ∀ y : Machine, p y.a y.v → y.f = x.f → P i y) :
    Segment X host P k [] x := by
  cases n with
  | zero =>
    exact .inl ⟨rfl,i,decrease.resolve_left (Nat.lt_irrefl 0),post x path rfl⟩
  | succ n =>
    right
    refine (first_of_reaches path x.f).mono ?_
    rintro y ⟨rest,eq⟩
    exact (of_reaches rest y.f).mono fun z hz => ⟨i,post z hz.1 (hz.2.trans eq)⟩

theorem Segment.runs (seg : Segment X host P k xs x) :
    Runs X host (Related P) xs x := by
  rcases seg with ⟨rfl,i,_,p⟩ | act
  · exact .done ⟨i,p⟩
  · exact .compute act fun _ r => r

theorem StepRule.simulate (step : StepRule m im n X host R)
    (path : Prefix m im n a xs b) (ready : Related (R a) x) :
    Runs X host (Related (R b)) xs x := by
  induction path generalizing x with
  | nil => exact .done ready
  | cons ok now rest ih =>
    obtain ⟨k,live⟩ := ready
    exact (step live ok now rest.initial).runs.bind (fun _ hit => ih hit)

#print axioms Segment.reaches
#print axioms StepRule.simulate

end LeanExe.X86.Execution
