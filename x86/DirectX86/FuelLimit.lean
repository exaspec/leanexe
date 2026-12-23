module

public import DirectX86.FuelDivergence

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a b : Source α}
    {n fuel : Nat} {xs : List (Request α)} {out : ObservableOutcome}
    {X : _root_.X86.Demo.Setting} {s : Site} {h : Host α} {x : Machine}
    {st : Store α} {i : Nat} {args : List Value}

theorem Fuel.Advances.limit {c d : Config α} {ks}
    (adv : Advances c fuel) (path : Steps c ks d) (last : d.expr = out.toExpr) :
    fuel ≤ ks.length := by
  induction path generalizing fuel with
  | refl =>
    rename_i c
    obtain ⟨_, _, steps, bound, _⟩ := adv
    cases steps with
    | refl => exact bound
    | cons first _ =>
      obtain ⟨expr, store⟩ := c
      change expr = _ at last
      subst expr
      cases out with
      | done => exact False.elim (done_terminal first)
      | trapped => exact False.elim (trapped_terminal first)
  | cons first _ ih =>
    cases fuel with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.succ_le_succ (ih (adv.next first) last)

theorem Start.result (start : Start m im X s h i st args x)
    (v : Encoding.Spec.Validity.Module m) (resolved : h.resolved m)
    (entry : beginCall m im h.env i st args a)
    (matchFuel : ∀ k, Corresponds m im a (run k m i st args.reverse h.env))
    (p : Prefix m im n a xs b) (last : terminal b out) :
    ∃ ks, Steps a.config ks b.config ∧
      ∀ k, ks.length < k → run k m i st args.reverse h.env = result b out := by
  obtain ⟨ks, steps⟩ := p.steps
  refine ⟨ks, steps, ?_⟩
  intro k enough
  rcases matchFuel k with short | ⟨_, _, _, _, q, other, reply⟩
  · exact False.elim (Nat.not_lt_of_ge ((start.advances v resolved entry short).limit steps last) enough)
  obtain ⟨_, rfl, rfl⟩ := p.unique last q other
  exact reply.symm

theorem Start.result_iff (start : Start m im X s h i st args x)
    (v : Encoding.Spec.Validity.Module m) (resolved : h.resolved m)
    (entry : beginCall m im h.env i st args a)
    (matchFuel : ∀ k, Corresponds m im a (run k m i st args.reverse h.env))
    {r : Result α} (known : r ≠ .OutOfFuel) :
    (∃ n xs b out, Prefix m im n a xs b ∧ terminal b out ∧ Execution.result b out = r) ↔
      ∃ j, ∀ k, j ≤ k → run k m i st args.reverse h.env = r := by
  constructor
  · rintro ⟨_, _, _, _, p, last, rfl⟩
    obtain ⟨ks, _, eq⟩ := start.result v resolved entry matchFuel p last
    exact ⟨ks.length+1, eq⟩
  · rintro ⟨n, steady⟩
    have h := matchFuel n
    rw [steady n (Nat.le_refl _)] at h
    exact h.resolve_left known

#print axioms Start.result
#print axioms Start.result_iff

end LeanExe.X86.Execution
