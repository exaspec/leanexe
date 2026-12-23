module

public import DirectX86.Resource

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a b c d : Source α}
    {xs ys : List (Request α)} {n k : Nat} {out other : ObservableOutcome}

theorem Move.unique (h : Move m im a xs b) (g : Move m im a ys c) : xs = ys ∧ b = c := by
  cases h with
  | step x =>
    cases g with
    | step y =>
      obtain ⟨rfl, rfl⟩ := step_deterministic x y
      exact ⟨rfl, rfl⟩

theorem terminal.noMove (endAt : terminal a out) (h : Move m im a xs b) : False := by
  cases h with
  | @step x y kind stack step =>
    obtain ⟨expr, store⟩ := x
    change expr = _ at endAt
    subst expr
    cases out with
    | done => exact done_terminal step
    | trapped => exact trapped_terminal step

theorem terminal.same (e : terminal b out) (f : terminal b other) : out = other := by
  have := e.symm.trans f
  cases out <;> cases other <;> simp_all only [ObservableOutcome.toExpr, Expr.done.injEq,
    Expr.trapped.injEq, reduceCtorEq]

theorem Prefix.initial (p : Prefix m im n a xs b) : a.charges.sum ≤ n := by
  cases p <;> assumption

theorem Prefix.safe (p : Prefix m im n a xs b) (e : terminal b out) :
    a.config.Safe := by
  induction p with
  | @nil s _ =>
    obtain ⟨⟨expr, store⟩, _⟩ := s
    change expr = _ at e
    subst expr
    intro trace final path
    cases path with
    | refl =>
      cases out <;> exact ⟨none, rfl⟩
    | cons step _ =>
      cases out with
      | done => exact False.elim (done_terminal step)
      | trapped => exact False.elim (trapped_terminal step)
  | cons _ now _ ih =>
    cases now with
    | step step =>
      intro trace final path
      cases path with
      | refl => exact ⟨_, stepChecked?_complete step⟩
      | cons next rest =>
        obtain ⟨rfl, rfl⟩ := step_deterministic step next
        exact ih e rest

theorem Prefix.remainder (p : Prefix m im n a xs b) (e : terminal b out)
    (q : Prefix m im k a ys c) : ∃ zs, xs = ys ++ zs ∧ Prefix m im n c zs b := by
  induction q generalizing xs with
  | nil => exact ⟨xs, rfl, p⟩
  | cons _ first _ ih =>
    cases p with
    | nil => exact False.elim (e.noMove first)
    | cons _ step rest =>
      obtain ⟨rfl, rfl⟩ := step.unique first
      obtain ⟨zs, eq, suffix⟩ := ih rest
      exact ⟨zs, by rw [eq, List.append_assoc], suffix⟩

theorem Prefix.unique (p : Prefix m im n a xs b) (e : terminal b out)
    (q : Prefix m im k a ys c) (f : terminal c other) : xs = ys ∧ b = c ∧ out = other := by
  obtain ⟨zs, eq, suffix⟩ := p.remainder e q
  cases suffix with
  | nil => exact ⟨by simpa using eq, rfl, e.same f⟩
  | cons _ next _ => exact False.elim (f.noMove next)

theorem Prefix.no_stop {st} (p : Prefix m im n a xs b) (e : terminal b out)
    (q : Stopped m im n a ys st) : False := by
  rcases q with ⟨low, _⟩ | ⟨c, d, path, next, over, _⟩
  · exact Nat.not_lt_of_ge p.initial low
  obtain ⟨_, _, suffix⟩ := p.remainder e path
  cases suffix with
  | nil => exact e.noMove next
  | cons _ first rest =>
    obtain ⟨_, rfl⟩ := first.unique next
    exact Nat.not_lt_of_ge rest.initial over

theorem Prefix.no_loop (p : Prefix m im n a xs b) (e : terminal b out)
    {run trace} (q : Infinite m im k a run trace) : False := by
  induction p generalizing run trace with
  | nil =>
    have now := (q.2 0).2
    rw [q.1] at now
    exact e.noMove now
  | cons _ first rest ih =>
    have now := (q.2 0).2
    rw [q.1] at now
    have eq := (now.unique first).2
    exact ih e (run := fun i => run (i+1)) (trace := fun i => trace (i+1))
      ⟨eq, fun i => q.2 (i+1)⟩

#print axioms Prefix.safe
#print axioms Prefix.unique
#print axioms Prefix.no_stop
#print axioms Prefix.no_loop

end LeanExe.X86.Execution
