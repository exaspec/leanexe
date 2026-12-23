module

public import DirectX86.StringAddress

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {m : Contents} {r : Regs} {i n k : Nat} {v q : U64} {j : StringInstr}

def twin (src dst : U64) :=
  dst - Bits.sext 64 (Bits.slice (dst-src) 0 12)

theorem twin_offset (src dst : U64) :
    (twin src dst).toNat % 4096 = src.toNat % 4096 := by
  unfold twin Bits.sext Bits.slice Bits.zext
  simp only [Bits.toNat,BitVec.toNat_sub,BitVec.toNat_signExtend,BitVec.toNat_setWidth,
    BitVec.ushiftRight_zero]
  split <;> omega

theorem twin_outside {src dst : U64} (ne : twin src dst ≠ src) (hi : i < 8) (hk : k < 8) :
    (twin src dst + Bits.ofNat 64 i).toNat ≠ src.toNat + k := by
  have low := twin_offset src dst
  have diff : (twin src dst).toNat ≠ src.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq)
  simp only [Bits.toNat, Bits.ofNat, BitVec.toNat_add,BitVec.toNat_ofNat] at *
  omega

theorem no_tags {src dst : U64} (first : src.toNat < 2^47) (second : dst.toNat < 2^47) :
    (Bits.zext 64 (src ^^^ dst)) >>> 48 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [Bits.zext, BitVec.setWidth_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_xor,BitVec.toNat_ofNat]
  have := Nat.xor_lt_two_pow first second
  unfold Bits.toNat at this
  omega

def inWindow (all index : Nat) (dst la : U64) : Bool :=
  let bytes := fun count => Bits.ofNat 64 (min 128 (count * 8))
  Bits.ult (la - dst + bytes index) (bytes index + bytes (all-index))

theorem window_inside {dst la : U64} (index : i < n) (low : q.toNat + 8*n < 2^47)
    (atWord : dst.toNat = q.toNat + 8*i) (hit : inWindow n i dst la = true) :
    q.toNat ≤ la.toNat ∧ la.toNat < q.toNat + 8*n := by
  simp only [inWindow,Bits.ult,ltb_iff,Bits.toNat,Bits.ofNat,BitVec.toNat_add,
    BitVec.toNat_sub,BitVec.toNat_ofNat] at hit
  have := la.isLt
  unfold Bits.toNat at low atWord ⊢
  omega

def Window (s : WpEnv) (r : Regs) (q : U64) :=
  s.space.Apart ∧ ∀ i, i < (r.gpr.get .rcx).toNat →
    ∀ la, inWindow (s.env.start.gpr.get .rcx).toNat
      ((s.env.start.gpr.get .rcx).toNat - ((r.gpr.get .rcx).toNat - i)) (addr q i) la →
      la.toNat < 2^47 ∧ (s.space.lookup .write la.toNat).isSome

theorem target_test {dst la : U64} (df : r.flags.df = false) :
    copy.isTarget i (la - dst) s.env r =
      .ret (inWindow (s.env.start.gpr.get .rcx).toNat
        ((s.env.start.gpr.get .rcx).toNat - ((r.gpr.get .rcx).toNat - i)) dst la,r) := by
  rw [StringInstr.isTarget]
  refine bind_done (a := s.env.start) rfl ?_
  refine bind_done (a := (r.gpr.get .rcx).toNat) (r' := r) ?_ ?_
  · change Prog.ret ((Bits.zext 64 (r.gpr.get .rcx)).toNat,r) = _
    rw [Bits.zext, BitVec.setWidth_eq]
  · refine bind_done (a := r) rfl ?_
    rw [df, show copy.addressSize.bits = 64 by rfl, Bits.zext, BitVec.setWidth_eq]
    rfl

theorem not_written {src dst : U64} (o : Ordinary s.config r) (apart : s.space.Apart)
    (ne : twin src dst ≠ src) (lt : k < 8)
    (low : (twin src dst + Bits.ofNat 64 k).toNat < 2^47)
    (hit : (s.space.lookup .write (twin src dst + Bits.ofNat 64 k).toNat).isSome) :
    Observes s m r (· = false)
      (StringInstr.writesInto (block s .read src) (twin src dst + Bits.ofNat 64 k)) := by
  obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp hit
  have out : b ∉ block s .read src := by
    intro inside
    obtain ⟨j,hj,other⟩ := AddressSpace.mem_loc inside
    exact twin_outside ne lt hj (apart _ _ _ _ _ found other)
  have tr : Reads s m (· = b) false
      (Physical.translate (twin src dst + Bits.ofNat 64 k) ⟨.write,.user,.b64⟩) :=
    .of_resolves (.translate low found) (by simp) (by intro v eq; cases eq; rfl)
  rw [StringInstr.writesInto]
  refine Observes.bind (.done (o.programAccess _) rfl) ?_
  refine (Observes.lift tr.option).seq fun u hu => .pure ?_
  cases u with
  | none => rfl
  | some e => rw [hu _ rfl]; simp [overlap,out]

#print axioms twin_outside
#print axioms window_inside
#print axioms not_written

end LeanExe.X86.Memory.String
