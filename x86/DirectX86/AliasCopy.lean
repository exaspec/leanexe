module

public import DirectX86.AliasAddress

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {m : Contents} {r : Regs} {i : Nat} {p v q w : U64} {kind : AccessKind}
    {j : StringInstr}

theorem show_only {c : Choice} {b : Bool} :
    Observes s m r (fun u => u = true → b = true) (Sem.showsIf c b) := by
  cases b
  · exact .pure id
  · exact Reads.mono (Observes.shows c) fun _ h => ⟨fun _ => rfl,h.2⟩

theorem near_other {src dst : U64} (a : src.toNat + 8 ≤ 2^47) (b : dst.toNat + 8 ≤ 2^47)
    {r : Regs} (near : (copy.repeats &&
      (twin src dst != src || (r.ignoresTags && Bits.zext 64 (src ^^^ dst) >>> 48 != 0#64)) &&
      twin src dst != dst && Bits.ult (Bits.sext 64 (Bits.slice (dst - src) 0 12) + 63#64) 127#64) = true) :
    twin src dst ≠ src := by
  have zero := no_tags (src := src) (dst := dst) (by omega) (by omega)
  simp only [zero,bne_self_eq_false,Bool.and_false,Bool.or_false,Bool.and_eq_true,bne_iff_ne] at near
  exact near.1.1.2

theorem one {seg : Seg} (o : Ordinary s.config r)
    (flat : Segmentation.longModeBase r seg = 0#64) (h : WordAt s m kind p v) :
    Sem.linearAddress seg (Bits.zext 64 p) 1 kind s.env r = .ret (p,r) := by
  rw [Bits.zext, BitVec.setWidth_eq]
  have span : Span p 1 := ⟨by have := h.low; omega, by decide⟩
  exact o.linear (.flat flat span) span

theorem unaliased (win : Window s r q) (lt : i < (r.gpr.get .rcx).toNat) (o : Ordinary s.config r)
    (df : r.flags.df = false) (si : r.gpr.get .rsi = p) (di : r.gpr.get .rdi = q)
    (a : WordAt s m .read (addr p i) v) (b : WordAt s m .write (addr q i) w) :
    Observes s m r (· = false) (copy.aliased .ds i (block s .read (addr p i))) := by
  rw [StringInstr.aliased]
  have ps := pointer (op := .movs .ds .counted) (i := i) (s := s) df si
  have pd := pointer (op := .movs .ds .counted) (i := i) (s := s) df di
  refine Observes.bind (.done ps rfl) ?_
  refine Observes.bind (.done (one (seg := .ds) o rfl a) rfl) ?_
  refine Observes.bind (.done pd rfl) ?_
  refine Observes.bind (.done (one (seg := .es) o rfl b) rfl) ?_
  refine Observes.bind (.done ps rfl) ?_
  refine Observes.bind (.done pd rfl) ?_
  refine Observes.bind (.done (v := r) rfl rfl) ?_
  refine show_only.seq fun u yes => ?_
  cases u
  · exact .pure rfl
  · have ne := near_other (r := r) a.low b.low (yes rfl)
    refine (Observes.lift upto).seq fun j hj => ?_
    rw [a.length] at hj
    let la := twin (addr p i) (addr q i) + Bits.ofNat 64 j
    refine Observes.bind (.done (v := r) rfl rfl) ?_
    refine Observes.bind (.done (target_test (i := i) (la := la) (dst := addr q i) df) rfl) ?_
    simp only
    split
    · rename_i written
      rw [Bool.and_eq_true] at written
      have hit := written.2
      obtain ⟨low,found⟩ := win.2 i lt la hit
      exact not_written o win.1 ne (by omega) low found
    · exact .pure rfl

#print axioms unaliased

end LeanExe.X86.Memory.String
