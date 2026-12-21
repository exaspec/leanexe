module

public import DirectX86.Terminal

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a b c : Source α}
    {xs ys : List (Request α)} {n k : Nat} {out : ObservableOutcome} {st t : Store α}
    {X : _root_.X86.Demo.Setting} {s : Site} {h : Host α} {x : Machine}

theorem Stopped.induct (P : Source α → List (Request α) → Prop)
    (short : ∀ a, n < a.charges.sum → st = a.config.store.wasm → P a [])
    (step : ∀ {a b xs ys}, a.charges.sum ≤ n → Move m im a xs b → P b ys → P a (xs ++ ys))
    (halt : Stopped m im n a xs st) : P a xs := by
  rcases halt with ⟨over, rfl, eq⟩ | ⟨b, c, path, move, over, eq⟩
  · exact short a over eq
  induction path with
  | nil fits =>
    exact step (ys := []) fits move (short c over (eq.trans (move.unchanged fits over).symm))
  | cons fits now rest ih => exact step fits now (ih move eq)

theorem Stopped.at_entry (halt : Stopped m im n a xs st) (low : n < a.charges.sum) :
    xs = [] ∧ st = a.config.store.wasm := by
  rcases halt with ⟨_, ret⟩ | ⟨_, _, path, _⟩
  · exact ret
  exact False.elim (Nat.not_lt_of_ge path.initial low)

theorem Stopped.tail (halt : Stopped m im n a xs st) (fits : a.charges.sum ≤ n)
    (first : Move m im a ys b) : ∃ zs, xs = ys ++ zs ∧ Stopped m im n b zs st := by
  rcases halt with ⟨low, _⟩ | ⟨c, d, path, move, over, eq⟩
  · exact False.elim (Nat.not_lt_of_ge fits low)
  cases path with
  | nil =>
    obtain ⟨rfl, rfl⟩ := first.unique move
    exact ⟨[], rfl, .inl ⟨over, rfl, eq.trans (first.unchanged fits over).symm⟩⟩
  | cons ok now rest =>
    obtain ⟨rfl, rfl⟩ := now.unique first
    exact ⟨_, rfl, .inr ⟨_, _, rest, move, over, eq⟩⟩

theorem Stopped.unique (halt : Stopped m im n a xs st) (also : Stopped m im n a ys t) :
    xs = ys ∧ st = t := by
  refine halt.induct (fun b zs => ∀ us, Stopped m im n b us t → zs = us ∧ st = t)
    ?_ ?_ ys also
  · intro b low eq us stopped
    obtain ⟨rfl, same⟩ := stopped.at_entry low
    exact ⟨rfl, eq.trans same.symm⟩
  · intro b c es fs fits move ih us stopped
    obtain ⟨gs, rfl, after⟩ := stopped.tail fits move
    obtain ⟨rfl, same⟩ := ih gs after
    exact ⟨rfl, same⟩

theorem Stopped.no_loop (halt : Stopped m im n a xs st)
    {run trace} (inf : Infinite m im n a run trace) : False := by
  refine halt.induct (fun b _ => ∀ f g, Infinite m im n b f g → False) ?_ ?_ run trace inf
  · intro b low _ f g path
    have ok := (path.2 0).1
    rw [path.1] at ok
    exact Nat.not_lt_of_ge ok low
  · intro b c es fs _ move ih f g path
    have first := (path.2 0).2
    rw [path.1] at first
    exact ih (fun i => f (i+1)) (fun i => g (i+1))
      ⟨(first.unique move).2, fun i => path.2 (i+1)⟩

theorem Prefix.weaken (p : Prefix m im n a xs b) (enough : n ≤ k) : Prefix m im k a xs b := by
  induction p with
  | nil ok => exact .nil (Nat.le_trans ok enough)
  | cons ok step _ ih => exact .cons (Nat.le_trans ok enough) step ih

theorem StoppedAt.stopped (stop : StoppedAt m im n k a xs st) (le : k ≤ n) :
    Stopped m im n a xs st := by
  rcases stop with short | ⟨u, v, p, act, over, eq⟩
  · exact .inl short
  exact .inr ⟨u, v, p.weaken le, act, over, eq⟩

theorem Infinite.weaken {run trace} (inf : Infinite m im k a run trace) (le : k ≤ n) :
    Infinite m im n a run trace :=
  ⟨inf.1, fun i => ⟨Nat.le_trans (inf.2 i).1 le, (inf.2 i).2⟩⟩

theorem Simulation.of_terminal (p : Prefix m im s.budget.toNat a xs b) (e : terminal b out)
    (run : ∀ {k}, Prefix m im k a xs b → Runs X (callbackAt m im X s h k)
      (matchesResult m im X s h x b.config.store.wasm out) xs x) :
    Simulation m im X s h x a := by
  refine ⟨p.safe e, ?_, ?_, ?_⟩
  · intro k _ ys last observed path final
    obtain ⟨rfl, rfl, rfl⟩ := p.unique e path final
    exact run path
  · intro _ le _ _ stop
    exact False.elim (p.no_stop e (stop.stopped le))
  · intro _ _ _ _ infinite
    exact False.elim (p.no_loop e infinite)

theorem Simulation.of_stopped (safe : a.config.Safe)
    (stop : Stopped m im s.budget.toNat a xs st)
    (run : ∀ {k}, k ≤ s.budget.toNat → StoppedAt m im s.budget.toNat k a xs st →
      Runs X (callbackAt m im X s h k) (Returned m im X s h x st 4 []) xs x) :
    Simulation m im X s h x a := by
  refine ⟨safe, ?_, ?_, ?_⟩
  · intro _ le _ _ _ path final
    exact False.elim ((path.weaken le).no_stop final stop)
  · intro k le _ _ stopped
    obtain ⟨rfl, rfl⟩ := stop.unique (stopped.stopped le)
    exact run le stopped
  · intro k le _ _ infinite
    exact False.elim (stop.no_loop (infinite.weaken le))

#print axioms Stopped.unique
#print axioms Simulation.of_terminal
#print axioms Simulation.of_stopped

end LeanExe.X86.Execution
