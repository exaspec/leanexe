module

public import LeanExe.Optimization.Bodies

@[expose] public section

/-! Choose between verified alternatives using an executable cost. A missing
measurement disqualifies a candidate. The baseline must be measurable. -/

namespace LeanExe.Optimization

open Wasm

abbrev Cost := Module → Except String Nat

theorem Equivalent.refl (m : Module) : Equivalent m m :=
  ⟨rfl, rfl, fun _ _ _ _ _ => .inl rfl⟩

/-- Compare successful candidates from the same input. -/
def Beats (cost : Cost) (src : Module) (score : Nat) (p : Pass Equivalent) : Prop :=
  ∀ m n, p.run src = .ok m → cost m = .ok n → score ≤ n

def Minimum (cost : Cost) (passes : List (Pass Equivalent)) (src dst : Module) : Prop :=
  Equivalent src dst ∧ ∃ before after,
    cost src = .ok before ∧ cost dst = .ok after ∧ after ≤ before ∧
    ∀ p ∈ passes, Beats cost src after p

namespace Select

structure Candidate (cost : Cost) (src : Module) where
  output : Module
  score : Nat
  sound : Equivalent src output
  measured : cost output = .ok score

def consider {cost : Cost} {src : Module} (prev : Candidate cost src)
    (p : Pass Equivalent) :
    { c : Candidate cost src // c.score ≤ prev.score ∧ Beats cost src c.score p } :=
  match h : p.run src with
  | .error _ => ⟨prev, (Nat.le_refl _), by intro m n hm; rw [h] at hm; contradiction⟩
  | .ok m =>
    match hc : cost m with
    | .error _ => ⟨prev, (Nat.le_refl _), by
        intro m' n hm hn
        rw [h] at hm
        cases hm
        rw [hc] at hn
        contradiction⟩
    | .ok n =>
      have wins (k : Nat) (le : k ≤ n) : Beats cost src k p := by
        intro m' n' hm hn
        rw [h] at hm
        cases hm
        rw [hc] at hn
        cases hn
        exact le
      if lt : n < prev.score then
        ⟨⟨m, n, p.sound h, hc⟩, Nat.le_of_lt lt, wins n (Nat.le_refl _)⟩
      else ⟨prev, (Nat.le_refl _), wins _ (Nat.le_of_not_gt lt)⟩

def choose {cost : Cost} {src : Module} (initial : Candidate cost src) :
    (ps : List (Pass Equivalent)) →
      { c : Candidate cost src // c.score ≤ initial.score ∧ ∀ p ∈ ps, Beats cost src c.score p }
  | [] => ⟨initial, (Nat.le_refl _), by simp⟩
  | p :: ps =>
    let rest := choose initial ps
    let best := consider rest.val p
    ⟨best.val, Nat.le_trans best.property.1 rest.property.1, by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact best.property.2
      · intro m n ok score
        exact Nat.le_trans best.property.1 (rest.property.2 q mem m n ok score)⟩

end Select

/-- A strict improvement wins. Ties keep the input, then favor alternatives
later in the list. Each alternative runs on the original module. -/
def leastCost (cost : Cost) (passes : List (Pass Equivalent)) : Pass (Minimum cost passes) where
  apply src :=
    match h : cost src with
    | .error msg => .error msg
    | .ok n =>
      let best := Select.choose (cost := cost) (src := src) ⟨src, n, .refl src, h⟩ passes
      .ok ⟨best.val.output, best.val.sound, n, best.val.score, h,
        best.val.measured, best.property.1, best.property.2⟩

theorem leastCost_sound {cost : Cost} {passes : List (Pass Equivalent)} {src dst : Module}
    (h : (leastCost cost passes).run src = .ok dst) : Minimum cost passes src dst :=
  (leastCost cost passes).sound h

end LeanExe.Optimization
