module

public import DirectX86.Partition

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {s : WpEnv} {x : InstrState} {n k : Nat} {loc : Loc} {ps qs : List Piece}
variable {α : Type} {Q : List α → InstrState → Prop}

theorem freely {β : Type} {d : Choice} {P : β → InstrState → Prop} {g : Bool → Prog β}
    (k : ∀ u, s.Wp (g u) x P) : s.Wp (Prog.shows d >>= g) x P :=
  ⟨trivial,fun b _ => k b⟩

theorem reorder {passes : α → α → Bool} {xs : List α}
    (k : ∀ ys, ys.Perm xs → Q ys x) : s.Wp (Prog.reorder passes xs) x Q := by
  induction xs generalizing Q with
  | nil => exact k _ .nil
  | cons a xs ih =>
    rw [Prog.reorder]
    refine .bind (ih (fun later perm => ?_))
    have insert (i) : Q (later.take i ++ a :: later.drop i) x := by
      refine k _ (List.perm_cons_append_cons a ?_).symm
      rw [List.take_append_drop]
      exact perm.symm
    rw [Prog.anyUpTo]
    split
    · exact insert 0
    · exact ⟨trivial, fun i _ => insert i⟩

theorem shuffle {d : Choice} {xs : List α}
    (k : ∀ ys, ys.Perm xs → Q ys x) : s.Wp (Prog.shuffle d xs) x Q := by
  rw [Prog.shuffle, Prog.reorders]
  split
  · exact k _ .rfl
  · refine freely fun u => ?_
    cases u
    · exact k _ .rfl
    · exact reorder k

theorem grain {writing : Bool} {skew : Nat} {P : (Nat → Bool) → InstrState → Prop}
    (k : ∀ f, P f x) : s.Wp (Physical.grain .ordinary writing skew n) x P := by
  rw [Physical.grain]
  refine freely fun u => ?_
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte, Prog.showsIf]
    split
    · exact freely fun _ => k _
    · exact k _
  · simp only [↓reduceIte, Physical.fineGrain, Physical.words]
    exact .bind (freely fun _ => k _)

def Pieces (ps : List Piece) (loc : Loc) : Prop :=
  ∃ qs, ps.Perm qs ∧ Partition qs 0 loc

theorem split {cpu : CpuModel} {writing : Bool} {P : List Piece → InstrState → Prop}
    (k : ∀ ps, Pieces ps loc → P ps x) :
    s.Wp (Physical.split cpu .ordinary writing ⟨0,loc⟩) x P := by
  have whole := k _ ⟨_,.rfl,Partition.one loc 0⟩
  rw [Physical.split, Physical.tears]
  cases Physical.tearing cpu .ordinary (loc.headD 0) loc.length with
  | none => exact whole
  | some d =>
    refine freely fun u => ?_
    cases u
    · exact whole
    · refine .bind (grain fun f => ?_)
      exact shuffle (fun ps perm => k ps ⟨_,perm,Partition.cut f loc⟩)

theorem Pieces.addresses (h : Pieces ps loc) : (ps.flatMap Piece.loc).Perm loc := by
  obtain ⟨qs,perm,part⟩ := h
  rw [← part.addresses]
  exact perm.flatMap_right _

#print axioms split

end LeanExe.X86.Memory
