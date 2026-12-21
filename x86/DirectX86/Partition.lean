module

public import DirectX86.InWord

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

inductive Partition : List Piece → Nat → Loc → Prop
  | nil {k} : Partition [] k []
  | cons {k ps} {l r : Loc} (rest : Partition ps (k+l.length) r) :
      Partition (⟨k,l⟩ :: ps) k (l ++ r)

namespace Partition

variable {loc : Loc} {k : Nat} {ps : List Piece}

theorem one (loc : Loc) (k : Nat) : Partition [⟨k,loc⟩] k loc := by
  simpa using cons (l := loc) (k := k) nil

theorem groups (starts : Nat → Bool) (loc : Loc) (k : Nat) :
    Partition ((Physical.groups starts k loc).map fun g => ⟨g.1,g.2⟩) k loc := by
  induction loc generalizing k with
  | nil => exact nil
  | cons a loc ih =>
    rw [Physical.groups]
    specialize ih (k+1)
    generalize Physical.groups starts (k+1) loc = gs at ih ⊢
    cases gs with
    | nil =>
      cases ih
      exact one [a] k
    | cons g gs =>
      rw [List.map_cons] at ih
      rw [Physical.join]
      split
      · exact cons (l := [a]) ih
      · obtain ⟨i,t⟩ := g
        cases ih with
        | cons rest =>
          refine cons (l := a :: t) ?_
          rw [List.length_cons, show k + (t.length + 1) = k+1+t.length by omega]
          exact rest

theorem cut (starts : Nat → Bool) (l : Loc) :
    Partition (Physical.cut starts ⟨0,l⟩) 0 l := groups _ _ _

theorem addresses (h : Partition ps k loc) : ps.flatMap Piece.loc = loc := by
  induction h with
  | nil => rfl
  | cons _ ih => rw [List.flatMap_cons, ih]

end Partition

end LeanExe.X86.Memory
