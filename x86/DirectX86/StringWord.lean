module

public import DirectX86.BatchRead

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

variable {s : WpEnv} {m : Contents} {r : Regs} {p v a : U64} {kind : AccessKind} {loc : Loc}

def block (s : WpEnv) (kind : AccessKind) (p : U64) := s.space.loc kind p.toNat 8

structure WordAt (s : WpEnv) (m : Contents) (kind : AccessKind) (p v : U64) : Prop where
  low : p.toNat + 8 ≤ 2^47
  held : PointsTo s.space s.footprint m kind p.toNat v.toBytes

namespace WordAt

theorem available (h : WordAt s m kind p v) : Available s.space kind p 8 := by
  refine ⟨h.low, fun j lt => ?_⟩
  obtain ⟨a,found,_⟩ := h.held.at (k := j) lt
  exact Option.isSome_of_eq_some found

theorem length (h : WordAt s m kind p v) : (block s kind p).length = 8 := by
  have e := congrArg List.length h.held.values
  rw [List.length_map] at e
  exact e

theorem locate {seg : Seg} (h : WordAt s m kind p v)
    (o : Ordinary s.config r) (flat : Segmentation.longModeBase r seg = 0#64) :
    Observes s m r (· = block s kind p) (Sem.locate seg p 8 kind) := by
  have span : Span p 8 := ⟨h.low, by decide⟩
  refine Observes.bind (.done (o.linearAligned (.flat flat span) span) rfl) ?_
  refine Observes.bind (.done (o.programAccess _) rfl) ?_
  refine .lift (.of_resolves (h.available.locate (by decide) (by decide)) (by simp) ?_)
  intro v heq
  cases heq
  rfl

end WordAt

#print axioms WordAt.locate

end LeanExe.X86.Memory
