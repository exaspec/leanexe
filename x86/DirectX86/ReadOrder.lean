module

public import DirectX86.ReadTree

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {α β γ : Type} {s : WpEnv} {m : Contents} {p : Prog α} {q : Prog β} {P : α → Prop}
    {Q : β → Prop} {R : γ → Prop} {d e : Bool}

inductive Paired (r : α → β → Prop) : List α → List β → Prop
  | nil : Paired r [] []
  | cons {a b xs ys} : r a b → Paired r xs ys → Paired r (a :: xs) (b :: ys)

namespace Reads

theorem overtake {resume : Prog β → Prog γ} (h : Reads s m Q d q)
    (k : ∀ e, d ≤ e → ∀ t, Reads s m Q e t → Reads s m R e (resume t)) :
    Reads s m R d (Prog.overtake resume q) := by
  induction h with
  | done now => rw [Prog.overtake]; exact k _ (by simp) _ (.done now)
  | fault hit =>
    rw [Prog.overtake]
    refine either fun u => ?_
    cases u
    · exact k _ (by simp) _ (.fault hit)
    · exact .fault hit
  | @ask d _ _ _ ok next ih =>
    rw [Prog.overtake]
    refine either fun u => ?_
    cases u
    · exact k _ (by simp) _ (.ask ok next)
    · refine .ask ok fun ans b hb => ih ans b hb fun e le => k e ?_
      exact Bool.le_trans (by cases b <;> simp) le

theorem interleave (h : Reads s m P d p) (right : Reads s m Q d q) :
    Reads s m (fun v => P v.1 ∧ Q v.2) d (Prog.interleave p q) := by
  suffices ∀ e, d ≤ e → ∀ t, Reads s m Q e t →
      Reads s m (fun v => P v.1 ∧ Q v.2) e (Prog.interleave p t) from
    this _ (by simp) _ right
  clear right
  induction h with
  | done ha =>
    intro e le t ht
    rw [Prog.interleave]
    exact ht.seq fun _ hb => .done ⟨ha,hb⟩
  | fault hit =>
    intro e le t ht
    rw [Prog.interleave]
    refine ht.overtake fun u hu _ _ => ?_
    exact (Reads.fault hit).weaken (Bool.le_trans le hu)
  | @ask d _ _ _ ok _ ih =>
    intro e le t ht
    rw [Prog.interleave]
    refine ht.overtake fun u hu rest hr => .ask ok fun ans b hb =>
      ih ans b hb _ ?_ _ (hr.weaken ?_)
    · cases b <;> simp [Bool.le_trans le hu]
    · cases b <;> simp

theorem all {ts : List (Prog α)} {ps : List (α → Prop)}
    (rel : Paired (fun t A => Reads s m A d t) ts ps) :
    Reads s m (fun xs => Paired (fun a A => A a) xs ps) d
      (Prog.interleaveAll ts) := by
  induction rel with
  | nil => rw [Prog.interleaveAll]; exact .done .nil
  | cons run _ ih =>
    rw [Prog.interleaveAll]
    exact (run.interleave ih).seq fun _ pair => .done (.cons pair.1 pair.2)

end Reads

#print axioms Reads.all

end LeanExe.X86.Memory
