module

public import DirectX86.ExecutionGoal

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep
variable {α : Type} {m : Module} {im : Native.Image} {a b c : Source α}
  {xs ys : List (Request α)} {n : Nat}

theorem Move.over (h : Move m im a xs b) (ok : a.charges.sum ≤ n)
    (over : n < b.charges.sum) :
    xs = [] ∧ ∃ i, m.imports.length ≤ i ∧
      SmallStep.Step a.config (.instruction (.call i)) b.config ∧
      b.charges = charge m im i :: a.charges := by
  cases h with
  | @step x y k stack step =>
    change n < ((live m im stack k).map Activation.bytes).sum at over
    change (stack.map Activation.bytes).sum ≤ n at ok
    unfold live at over
    split at over
    · rename_i i
      simp only [List.map_cons, List.sum_cons, nested] at over
      split at over
      · simp at over; omega
      next orig =>
        have defined : m.imports.length ≤ i := by
          apply Nat.le_of_not_gt
          intro h
          simp [allocate, charge, h] at over
          omega
        refine ⟨by unfold effects; cases x.expr <;> rfl, i, defined, step, ?_⟩
        simp only [Source.charges, live, List.map_cons, nested, ite_eq_right orig, allocate]
    · cases stack <;> simp_all <;> omega
    · omega

theorem Move.unchanged (h : Move m im a xs b) (ok : a.charges.sum ≤ n)
    (over : n < b.charges.sum) : b.config.store.wasm = a.config.store.wasm := by
  obtain ⟨_, _, _, act, _⟩ := h.over ok over
  generalize a.config = x at act ⊢
  generalize b.config = y at act ⊢
  cases act <;> first | rfl | contradiction

theorem Prefix.fits (h : Prefix m im n a xs b) : b.charges.sum ≤ n := by
  induction h with
  | nil fits => exact fits
  | cons _ _ _ ih => exact ih

theorem Reserved.of_budget {s : Site} {env : HostEnv α} {i : Nat} {st : Store α} {args}
    (room : s.stackLow + s.budget.toNat + 8 ≤ s.stackTop) : Reserved m im s env i st args :=
  fun _ _ _ _ path => Nat.le_trans path.fits (by unfold Site.stackBytes; omega)

theorem Reserved.entry {s : Site} {env : HostEnv α} {i : Nat} {st : Store α} {args}
    (h : Reserved m im s env i st args) (start : beginCall m im env i st args a)
    (ok : charge m im i ≤ s.budget.toNat) : charge m im i ≤ s.stackBytes := by
  have eq : a.charges.sum = charge m im i := by simp [Source.charges,start.2,allocate]
  rw [← eq] at ok ⊢
  exact h _ start _ _ (.nil ok)

theorem Prefix.trans (h : Prefix m im n a xs b) (k : Prefix m im n b ys c) :
    Prefix m im n a (xs ++ ys) c := by
  induction h with
  | nil => exact k
  | cons ok act _ ih => rw [List.append_assoc]; exact .cons ok act (ih k)

theorem Prefix.cut (h : Prefix m im n a xs b) (budget : Nat) :
    Prefix m im budget a xs b ∨
    ∃ es st, List.IsPrefix es xs ∧ Stopped m im budget a es st := by
  induction h with
  | @nil a _ =>
    by_cases ok : a.charges.sum ≤ budget
    · exact .inl (.nil ok)
    · exact .inr ⟨[], _, ⟨[], rfl⟩, .inl ⟨Nat.lt_of_not_ge ok, rfl, rfl⟩⟩
  | @cons a b c xs ys _ now _ ih =>
    by_cases ok : a.charges.sum ≤ budget
    · rcases ih with done | ⟨es, st, pre, stopped⟩
      · exact .inl (.cons ok now done)
      · obtain ⟨zs, rfl⟩ := pre
        right
        refine ⟨xs ++ es, st, ⟨zs, List.append_assoc ..⟩, .inr ?_⟩
        rcases stopped with ⟨over, rfl, same⟩ | ⟨d, e, path, act, over, same⟩
        · have eq := (now.over ok over).1
          subst xs
          exact ⟨a, b, .nil ok, now, over, same.trans (now.unchanged ok over)⟩
        · exact ⟨d, e, .cons ok now path, act, over, same⟩
    · exact .inr ⟨[], _, ⟨_, rfl⟩, .inl ⟨Nat.lt_of_not_ge ok, rfl, rfl⟩⟩

def FiniteOutcome (m : Module) (im : Native.Image) (X : _root_.X86.Demo.Setting)
    (s : Site) (h : Host α) (x : Machine) (a : Source α) (xs : List (Request α))
    (last : Source α) (out : ObservableOutcome) :=
  (Prefix m im s.budget.toNat a xs last ∧ Runs X (callback m im X s h)
    (matchesResult m im X s h x last.config.store.wasm out) xs x) ∨
  ∃ es st, List.IsPrefix es xs ∧ Stopped m im s.budget.toNat a es st ∧
    Runs X (callback m im X s h) (Returned m im X s h x st 4 []) es x

theorem Simulation.run {X s} {h : Host α} {x : Machine} {r : Result α}
    (sim : Simulation m im X s h x a) (source : Corresponds m im a r) (known : r ≠ .OutOfFuel) :
    ∃ bound xs last out, Prefix m im bound a xs last ∧ terminal last out ∧ result last out = r ∧
      FiniteOutcome m im X s h x a xs last out := by
  obtain ⟨bound, xs, last, out, path, term, eq⟩ := source.resolve_left known
  refine ⟨bound, xs, last, out, path, term, eq, ?_⟩
  rcases path.cut s.budget.toNat with ok | ⟨es, st, pre, stopped⟩
  · exact .inl ⟨ok, sim.finish _ _ _ ok term⟩
  · exact .inr ⟨es, st, pre, stopped, sim.exhaust _ _ stopped⟩

#print axioms Move.over
#print axioms Prefix.cut
#print axioms Simulation.run

end LeanExe.X86.Execution
