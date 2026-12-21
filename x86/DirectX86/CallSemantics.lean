module

public import DirectX86.Infinite

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type}

def CorrectAt (m : Module) (im : Native.Image) (X : _root_.X86.Demo.Setting)
    (s : Site) (h : Host α) (x : Machine) (i : Nat) (st : Store α) (args : List Value) : Prop :=
  ∃ start, beginCall m im h.env i st args start ∧
    (∀ fuel, Corresponds m im start (run fuel m i st args.reverse h.env)) ∧
    Simulation m im X s h x start

variable {m : Module} {im : Native.Image} {a b : Source α}
    {xs : List (Request α)} {n k i : Nat} {out : ObservableOutcome} {st : Store α}
    {X : _root_.X86.Demo.Setting} {s : Site} {h : Host α} {x : Machine} {args : List Value}

theorem Prefix.weaken (p : Prefix m im n a xs b) (enough : n ≤ k) : Prefix m im k a xs b := by
  induction p with
  | nil ok => exact .nil (Nat.le_trans ok enough)
  | cons ok step _ ih => exact .cons (Nat.le_trans ok enough) step ih

theorem Runs.mono {dispatcher : Request α → Machine → (Machine → Prop) → Prop}
    {p q : Machine → Prop} (r : Runs X dispatcher p xs x) (post : ∀ y, p y → q y) :
    Runs X dispatcher q xs x := by
  simpa using r.bind (ys := []) (fun y hit => .done (post y hit))

theorem CorrectAt.finite (entry : beginCall m im h.env i st args a)
    (p : Prefix m im n a xs b) (endAt : terminal b out)
    (fuel : ∀ f, run f m i st args.reverse h.env = .OutOfFuel ∨
      run f m i st args.reverse h.env = result b out)
    (sim : Simulation m im X s h x a) : CorrectAt m im X s h x i st args := by
  refine ⟨a, entry, fun f => ?_, sim⟩
  rcases fuel f with low | eq
  · exact .inl low
  · exact .inr ⟨n, xs, b, out, p, endAt, eq.symm⟩

theorem CorrectAt.singleFrame (entry : beginCall m im h.env i st args a)
    (p : Prefix m im (charge m im i) a xs b) (endAt : terminal b out)
    (fuel : ∀ f, run f m i st args.reverse h.env = .OutOfFuel ∨
      run f m i st args.reverse h.env = result b out)
    (enough : charge m im i ≤ s.budget.toNat → Runs X (callback m im X s h)
      (matchesResult m im X s h x b.config.store.wasm out) xs x)
    (short : s.budget.toNat < charge m im i → Runs X (callback m im X s h)
      (Returned m im X s h x a.config.store.wasm 4 []) [] x) :
    CorrectAt m im X s h x i st args := by
  apply CorrectAt.finite entry p endAt fuel
  by_cases fits : charge m im i ≤ s.budget.toNat
  · exact .of_terminal (p.weaken fits) endAt (enough fits)
  · have over := Nat.lt_of_not_ge fits
    exact .of_stopped (p.safe endAt)
      (.inl ⟨by simpa [Source.charges, entry.2, allocate] using over, rfl, rfl⟩) (short over)

#print axioms CorrectAt.singleFrame

end LeanExe.X86.Execution
