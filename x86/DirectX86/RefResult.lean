module

public import DirectX86.RefPlan

/-! Recover an actual pending-list link from the final machine.
There may be arbitrarily many intervening reads and other writes. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

theorem History.link {α : Type} {a : Snapshot α} {X : Setting} {l : Layout} {base : U64}
    {v w : MachineView} {k : Nat} (h : History X l base a v k w) (i : Nat)
    (lt : i < k) (live : (a.walk i).writes)
    (frame : Separate l.sp l.n ((a.walk i).dest base))
    (last : ∀ j, i < j → j < k → (a.walk j).writes →
      Separate ((a.walk j).dest base) 1 ((a.walk i).dest base)) :
    Writable X w ((a.walk i).dest base) ((a.walk i).ws 2).toBitVec := by
  induction h with
  | start => omega
  | @step j _ _ _ effect ih =>
    by_cases eq : i = j
    · subst j
      rcases effect with ⟨_, update⟩ | ⟨no, _⟩
      · exact update.word frame
      · exact False.elim (no live)
    · have old := ih (by omega) fun t gt below => last t gt (by omega)
      rcases effect with ⟨yes, update⟩ | ⟨_, out⟩
      · have sep := last j (by omega) (by omega) yes
        exact ⟨⟨old.1.1, old.1.2.1, update.keep old.1.2.2 frame sep⟩,
          update.keep old.2 frame sep⟩
      · exact old.keep out frame

#print axioms History.link

end LeanExe.X86.Loop
