module

public import DirectX86.TranslationOrder

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {α β γ : Type} {space : AddressSpace} {s : WpEnv} {x : InstrState}
    {p : Prog α} {q : Prog β} {a : Option α} {b : Option β}

namespace Resolves

theorem overtake {resume : Prog β → Prog γ} {out : Option β → Option γ}
    (h : Resolves space q b) (stop : out none = none)
    (k : ∀ t y, Resolves space t y → Resolves space (resume t) (out y)) :
    Resolves space (Prog.overtake resume q) (out b) := by
  induction h with
  | ret => rw [Prog.overtake]; exact k _ _ (.ret _)
  | fault hit =>
    rw [Prog.overtake]
    refine either fun u => ?_
    cases u
    · exact k _ _ (.fault hit)
    · rw [stop]; exact .fault hit
  | ask ok next ih =>
    rw [Prog.overtake]
    refine either fun u => ?_
    cases u
    · exact k _ _ (.ask ok next)
    · refine .ask ok (fun ans d hd => ?_)
      cases d
      · exact ih ans false hd
      · simpa [stop] using ih ans true hd

def both (a : Option α) (b : Option β) := a.bind fun x => b.map (x, ·)

theorem interleave (h : Resolves space p a) (other : Resolves space q b) :
    Resolves space (Prog.interleave p q) (both a b) := by
  induction h generalizing q b with
  | ret v =>
    rw [Prog.interleave]
    refine other.seq ?_ ?_
    · rintro rfl; rfl
    · rintro z rfl; exact .ret _
  | fault hit =>
    rw [Prog.interleave]
    exact overtake (out := fun _ => none) other rfl (fun _ _ _ => .fault hit)
  | @ask r k replies v ok next ih =>
    rw [Prog.interleave]
    refine overtake (out := both v) other (by cases v <;> rfl) fun t y u => ?_
    refine .ask ok fun ans d hd => ?_
    cases d
    · exact ih ans false hd u
    · exact ih ans true hd u

theorem parallel {d : Choice} {p q : Prog α} {v w : α}
    (h : Resolves space p (some v)) (k : Resolves space q (some w)) :
    Resolves space (Prog.parAll d [p,q]) (some [v,w]) := by
  rw [Prog.parAll, Prog.reorders, ite_eq_right (by simp [leb_iff])]
  refine choice fun u => ?_
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte, Prog.mapM]
    refine h.bind ?_
    exact (k.bind (g := fun y => pure [y]) (.ret _)).bind (.ret _)
  · simp only [↓reduceIte, Prog.interleaveAll]
    have last : Resolves space (Prog.interleaveAll [q]) (some [w]) := by
      rw [Prog.interleaveAll, Prog.interleaveAll]
      exact (k.interleave (.ret [])).bind (.ret _)
    exact (h.interleave last).bind (.ret _)

end Resolves

#print axioms Resolves.parallel

end LeanExe.X86.Memory
