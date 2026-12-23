module

public import DirectX86.LinkKeep

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

structure Policy where
  keep : Nat → Prop := fun _ => True
  reset : Bool := false

def body : Policy := {}
def whole : Policy := {reset := true}
def outside (f : Frame) (i : Nat) : Prop :=
  (i < f.reservePos ∨ f.reservePos+4 ≤ i) ∧ (i < f.budgetPos ∨ f.budgetPos+4 ≤ i)

def ending (f : Frame) : Policy := {keep := outside f}

structure Span (pol : Policy) (a b : Builder) : Prop where
  grows : a.code.size ≤ b.code.size
  slots : pol.reset = false → a.slots ≤ b.slots
  retains : ∀ i, i < a.code.size → pol.keep i → b.code.data[i]? = a.code.data[i]?
  marks : ∀ {l p : Nat}, a.labels[l]? = some (some p) → b.labels[l]? = some (some p)
  links : ∀ {item}, item ∈ a.links → item ∈ b.links
  fields : ∀ {p l}, (p,l) ∈ b.links → (p,l) ∈ a.links ∨ (a.code.size ≤ p ∧ p+4 ≤ b.code.size)

variable {α β : Type} {a b c : Builder} {pol : Policy}

theorem Span.refl : Span pol a a :=
  ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ _ => rfl, id, id, Or.inl⟩

theorem Span.trans (x : Span pol a b) (y : Span pol b c) : Span pol a c := by
  refine ⟨Nat.le_trans x.grows y.grows, fun h => Nat.le_trans (x.slots h) (y.slots h),
    fun i hi k => (y.retains i (Nat.lt_of_lt_of_le hi x.grows) k).trans (x.retains i hi k),
    fun m => y.marks (x.marks m), fun m => y.links (x.links m), ?_⟩
  intro p l edge
  rcases y.fields edge with prev | ⟨lo, hi⟩
  · rcases x.fields prev with old | ⟨lo, hi⟩
    · exact .inl old
    · exact .inr ⟨lo, Nat.le_trans hi y.grows⟩
  · exact .inr ⟨Nat.le_trans x.grows lo, hi⟩

theorem Span.relax {q : Policy} (h : Span pol a b)
    (slots : q.reset = false → pol.reset = false)
    (keep : ∀ i, i < a.code.size → q.keep i → pol.keep i) : Span q a b :=
  {h with
    slots := fun d => h.slots (slots d)
    retains := fun i hi k => h.retains i hi (keep i hi k)}

theorem Span.body (h : Span Interval.body a b) : Span pol a b :=
  h.relax (fun _ => rfl) (fun _ _ _ => trivial)

def Stays (pol : Policy) (action : Build α) :=
  ∀ {a b : Builder} {x}, action.run a = .ok (x, b) → Span pol a b

namespace Stays

theorem weaken {act : Build α} (h : Stays body act) : Stays pol act :=
  fun run => (h run).body

theorem ret (x : α) : Stays pol (pure x) := by
  intro a b _ run
  cases run
  exact .refl

theorem fail (e : String) : Stays pol (α := α) (throw e) := by
  intro a b _ run
  contradiction

theorem lift (e : Except String α) : Stays pol (liftM e) := by
  intro a b _ run
  cases e <;> cases run
  exact .refl

theorem bind {x : Build α} {f : α → Build β} (one : Stays pol x)
    (rest : ∀ a, Stays pol (f a)) : Stays pol (x >>= f) := by
  intro a b v run
  rw [StateT.run_bind] at run
  cases step : x.run a with
  | error => rw [step] at run; contradiction
  | ok pair =>
    obtain ⟨w, c⟩ := pair
    rw [step] at run
    exact (one step).trans (rest w run)

theorem choose {d : Prop} [Decidable d] {x y : Build α} (left : Stays pol x)
    (right : Stays pol y) : Stays pol (if d then x else y) := by split <;> assumption

theorem forList {f : α → β → Build (ForInStep β)} (xs : List α) (b : β)
    (step : ∀ x z, Stays pol (f x z)) : Stays pol (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact ret _
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply bind (step a b)
    rintro (_ | x)
    · exact ret _
    · exact ih x

theorem forRange {f : Nat → β → Build (ForInStep β)} (r : Std.Legacy.Range) (b : β)
    (step : ∀ x z, Stays pol (f x z)) : Stays pol (forIn r b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forList _ _ step

end Stays

#print axioms Span.trans

end LeanExe.X86.Native.Interval
