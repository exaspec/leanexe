module

public import DirectX86.RankedStep

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm _root_.X86.Demo _root_.X86.User Dispatch

variable {α : Type} {m : Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {a b : Source α} {x : Machine} {i k n : Nat} {xs : List (Request α)}
    {host : Request α → Machine → (Machine → Prop) → Prop}
    {R : Source α → Nat → Machine → Prop}

variable {run : Nat → Source α} {trace : Nat → List (Request α)}

theorem interval.cons : interval trace i (k+1) = trace i ++ interval trace (i+1) k := by
  rw [interval, List.range'_succ, List.flatMap_cons, interval]

theorem StepRule.progress (step : StepRule m im n X host R)
    (inf : Infinite m im n a run trace) (ready : R (run i) k x) :
    ∃ d, Instruction X x
      (Runs X host (Related (R (run (i+d+1)))) (interval trace i (d+1))) := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    rcases step ready (inf.2 i).1 (inf.2 i).2 (inf.2 (i+1)).1 with
      ⟨silent,j,lt,next⟩ | act
    · obtain ⟨d,later⟩ := ih j lt next
      refine ⟨d+1,?_⟩
      rw [interval.cons, silent, List.nil_append, show i+(d+1)+1 = i+1+d+1 by omega]
      exact later
    · refine ⟨0,?_⟩
      simpa [interval] using act

theorem StepRule.continues (step : StepRule m im n X host R)
    (inf : Infinite m im n a run trace) (ready : Related (R a) x) :
    Continues X host x trace := by
  refine ⟨fun i => Related (R (run i)),by change Related (R (run 0)) x; rw [inf.1]; exact ready,?_⟩
  rintro i y ⟨k,live⟩
  exact step.progress inf live

theorem Simulation.of_steps
    (step : ∀ {k}, k ≤ s.budget.toNat → StepRule m im k X (callbackAt m im X s h k) R)
    (safe : a.config.Safe)
    (beginAt : a.charges.sum ≤ s.budget.toNat → Related (R a) x)
    (short : s.budget.toNat < a.charges.sum →
      Runs X (callback m im X s h) (Returned m im X s h x a.config.store.wasm 4 []) [] x)
    (finish : ∀ {b y out}, Related (R b) y → b.charges.sum ≤ s.budget.toNat → terminal b out →
      Runs X (callback m im X s h) (matchesResult m im X s h x b.config.store.wasm out) [] y)
    (fail : ∀ {b c y}, Related (R b) y → b.charges.sum ≤ s.budget.toNat → Move m im b [] c →
      s.budget.toNat < c.charges.sum →
      Runs X (callback m im X s h) (Returned m im X s h x b.config.store.wasm 4 []) [] y) :
    Simulation m im X s h x a := by
  refine ⟨safe,?_,?_,?_⟩
  · intro k le xs b out path last
    simpa using (StepRule.simulate (step le) path (beginAt (Nat.le_trans path.initial le))).bind
      (fun _ ready => (finish ready (Nat.le_trans path.fits le) last).silent
        (second := callbackAt m im X s h k))
  · rintro k le xs st (⟨low,rfl,rfl⟩ | ⟨b,c,path,act,low,rfl⟩)
    · exact (short low).silent
    · simpa using (StepRule.simulate (step le) path (beginAt (Nat.le_trans path.initial le))).bind
        (fun _ ready => (fail ready (Nat.le_trans path.fits le) act low).silent
          (second := callbackAt m im X s h k))
  · intro k le run trace inf
    exact StepRule.continues (step le) inf (beginAt (inf.1 ▸ Nat.le_trans (inf.2 0).1 le))

#print axioms StepRule.progress
#print axioms Simulation.of_steps

end LeanExe.X86.Execution
