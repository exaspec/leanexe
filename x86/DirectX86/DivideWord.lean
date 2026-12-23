module

public import DirectX86.WordDF

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open _root_.X86.Insn _root_.X86.User.WpEnv

def divC : Instr := .arithmetic (.div .unsigned .b64 (.reg (.low .rcx)) .set)

theorem divideWord {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (n d : UInt64) (nonzero : d ≠ 0)
    (rax : a.gpr.get .rax = n.toBitVec) (rdx : a.gpr.get .rdx = 0#64)
    (rcx : a.gpr.get .rcx = d.toBitVec)
    (k : ∀ f : Flags, f.df = a.flags.df →
      Q { (a.set .rax (n/d).toBitVec).set .rdx (n%d).toBitVec with flags := f } x.mem) :
    s.Computes divC a x Q := by
  rintro r _ rfl
  refine .bind (.done rfl ?_)
  have small := n.toBitVec.isLt
  have upper : n.toNat < 2^129 := Nat.lt_trans small (by decide)
  have less : d.toNat < 2^129 := Nat.lt_trans d.toBitVec.isLt (by decide)
  have wide : Bits.zext 129 (r.gpr.get .rdx ++ r.gpr.get .rax) = BitVec.ofNat 129 n.toNat := by
    rw [show r.gpr.get .rdx = _ from rdx, show r.gpr.get .rax = _ from rax]
    apply BitVec.eq_of_toNat_eq
    simp [Bits.zext,BitVec.toNat_append]
  have divisor : Bits.zext 129 (r.gpr.get .rcx) = BitVec.ofNat 129 d.toNat := by
    rw [show r.gpr.get .rcx = _ from rcx]
    apply BitVec.eq_of_toNat_eq
    simp [Bits.zext]
  have quot : (BitVec.ofNat 129 n.toNat / BitVec.ofNat 129 d.toNat : Bits 129) =
      Bits.zext 129 (n/d).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [Bits.zext,Nat.mod_eq_of_lt upper,Nat.mod_eq_of_lt less,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self n.toNat d.toNat) upper)]
  have rem : (BitVec.ofNat 129 n.toNat % BitVec.ofNat 129 d.toNat : Bits 129) =
      Bits.zext 129 (n%d).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [Bits.zext,Nat.mod_eq_of_lt upper,Nat.mod_eq_of_lt less,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le n.toNat d.toNat) upper)]
  have quotient : Bits.zext 64 (BitVec.ofNat 129 n.toNat / BitVec.ofNat 129 d.toNat : Bits 129) =
      (n/d).toBitVec := by rw [quot]; simp [Bits.zext]
  have remainder : Bits.zext 64 (BitVec.ofNat 129 n.toNat % BitVec.ofNat 129 d.toNat : Bits 129) =
      (n%d).toBitVec := by rw [rem]; simp [Bits.zext]
  have fits : Sign.overflows .unsigned 64 (BitVec.ofNat 129 n.toNat / BitVec.ofNat 129 d.toNat : Bits 129) =
      false := by rw [quot]; simp [Sign.overflows,Sign.extend,Bits.zext]
  rw [← quotient,← remainder,← wide,← divisor] at k
  rw [← wide,← divisor] at fits
  have nz : (r.gpr.get .rcx).toNat ≠ 0 := by
    rw [show r.gpr.get .rcx = _ from rcx]
    exact fun eq => nonzero (UInt64.toNat_inj.mp eq)
  have ok := Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr (mt beq_iff_eq.mp nz),fits⟩
  exact .bind (.done rfl (.bind (.done rfl (.bind (.done rfl (.bind (.done (when_false ok)
    (.bind (.done rfl (.bind (.done rfl (undefineDF fun _ df => ⟨rfl, _, rfl, k _ df⟩))))))))))))

#print axioms divideWord

end LeanExe.X86.Execution
