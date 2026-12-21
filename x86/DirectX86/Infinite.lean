module

public import DirectX86.Finite

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a : Source α}
    {n k : Nat} {run run' : Nat → Source α} {trace trace' : Nat → List (Request α)}

def Diverges (m : Module) (im : Native.Image) (a : Source α)
    (path : Nat → Source α) (trace : Nat → List (Request α)) : Prop :=
  path 0 = a ∧ ∀ i, Move m im (path i) (trace i) (path (i+1))

theorem Diverges.agree (p : Diverges m im a run trace) (q : Diverges m im a run' trace') :
    run = run' ∧ trace = trace' := by
  have same : ∀ i, run i = run' i := by
    intro i
    induction i with
    | zero => exact p.1.trans q.1.symm
    | succ i ih =>
      have first := p.2 i
      rw [ih] at first
      exact (first.unique (q.2 i)).2
  refine ⟨funext same, funext fun i => ?_⟩
  have first := p.2 i
  rw [same i] at first
  exact (first.unique (q.2 i)).1

theorem Infinite.diverges (p : Infinite m im n a run trace) : Diverges m im a run trace :=
  ⟨p.1, fun i => (p.2 i).2⟩

theorem Infinite.agree (p : Infinite m im n a run trace) (q : Infinite m im k a run' trace') :
    run = run' ∧ trace = trace' := p.diverges.agree q.diverges

theorem Move.step_exists {xs b} (h : Move m im a xs b) :
    ∃ kind, Step a.config kind b.config := by
  cases h with
  | step act => exact ⟨_, act⟩

theorem Infinite.follow (p : Infinite m im n a run trace) {ks y}
    (steps : Steps a.config ks y) : y = (run ks.length).config := by
  have follow : ∀ {start ks y}, Steps start ks y → ∀ i, start = (run i).config →
      y = (run (i + ks.length)).config := by
    intro start path last moves
    induction moves with
    | refl => exact fun _ eq => eq
    | cons head _ ih =>
      intro i eq
      obtain ⟨_, act⟩ := (p.2 i).2.step_exists
      rw [eq] at head
      have next := ih (i+1) (step_deterministic head act).2
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      exact next
  simpa using follow steps 0 (by rw [p.1])

theorem Infinite.safe (p : Infinite m im n a run trace) : a.config.Safe := by
  intro ks y steps
  rw [p.follow steps]
  obtain ⟨_, act⟩ := (p.2 ks.length).2.step_exists
  exact ⟨_, stepChecked?_complete act⟩

theorem Simulation.of_infinite {X s} {h : Host α} {x : Machine}
    (inf : Infinite m im s.budget.toNat a run trace)
    (native : ∀ {k}, k ≤ s.budget.toNat → Infinite m im k a run trace →
      Continues X (callbackAt m im X s h k) x trace) :
    Simulation m im X s h x a := by
  refine ⟨inf.safe, ?_, ?_, ?_⟩
  · intro _ le _ _ _ path endAt
    exact False.elim ((path.weaken le).no_loop endAt inf)
  · intro k le _ _ stopped
    exact False.elim ((stopped.stopped le).no_loop inf)
  · intro k le _ _ other
    obtain ⟨rfl, rfl⟩ := inf.agree other
    exact native le other

#print axioms Infinite.agree
#print axioms Simulation.of_infinite

end LeanExe.X86.Execution
