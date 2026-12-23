module

public import DirectX86.CopiedWords
public import DirectX86.DataOps

@[expose] public section

namespace LeanExe.X86.Execution.Bulk
open _root_.X86 X86.User X86.Insn X86.User.WpEnv X86.Demo Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {a : IntRegs} {v : InstrState} {Q : IntRegs → Contents → Prop}
    {n : Nat} {dst : U64} {old : List Byte}

def decrement : Instr := .arithmetic (.unary .dec .b32 (.inPlace (.reg (.low .rcx))) .set)
def writeA : Instr := .move (.mov .b64 (.mem (Memory.addr (some .rdi) 0) (.reg (.low .rax))))

theorem write (plain : Plain v.saved.user) (restarts : s.Restarts v)
    (ptr : a.gpr.get .rdi = dst) (aligned : dst.toNat % 8 = 0) (low : dst.toNat < 2^47)
    (held : PointsTo s.space s.footprint v.mem .write dst.toNat old) (size : old.length = 8)
    (k : Q a (s.space.store v.mem dst.toNat (a.gpr.get .rax).toBytes)) :
    s.Computes writeA a v Q := by
  rintro r o rfl
  have eq : Memory.atBase (intRegs r.user) (some .rdi) + 0#64 = dst := by
    rw [BitVec.add_zero]
    exact ptr
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (r' := r)
    (Memory.effective eq) ?_))))))
  exact Memory.store (n := 8) plain restarts rfl (by decide) (by omega) (by omega) o held size
    ⟨rfl, _, rfl, k⟩

theorem dec (k : ∀ f : Flags, f.zf = (GPR.low a.gpr .rcx - 1#32 == 0#32) →
    f.df = a.flags.df → Q {a.set .rcx ((GPR.low a.gpr .rcx - 1#32).setWidth 64) with flags := f}
      v.mem) : s.Computes decrement a v Q := by
  rintro r o rfl
  refine ⟨rfl,_,rfl,k _ ?_ ?_⟩ <;> rfl

theorem count (small : n+1 < 2^32) (cx : a.gpr.get .rcx = BitVec.ofNat 64 (n+1))
    (k : ∀ f : Flags, (f.zf = true ↔ n = 0) → f.df = a.flags.df →
      Q {a.set .rcx (BitVec.ofNat 64 n) with flags := f} v.mem) :
    s.Computes decrement a v Q := by
  refine dec fun f z df => ?_
  have left : GPR.low a.gpr .rcx - 1#32 = BitVec.ofNat 32 n := by
    unfold GPR.low
    rw [cx,BitVec.setWidth_ofNat_of_le (by decide),BitVec.ofNat_add,BitVec.add_sub_cancel]
  rw [left] at z ⊢
  have ext : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^32 by omega)]
  rw [ext]
  apply k _ _ df
  rw [z,beq_iff_eq]
  exact ⟨fun h => by
    have eq := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^32 by omega)] at eq
    exact eq,
    by rintro rfl; rfl⟩

theorem bump (g : Gpr) :
    SetsKeepingDF (GPR.aluImm .add g 8) g (fun t => t.get g + 8) :=
  GPR.aluImmDF _ _ _

theorem next (ptr : U64) (i : Nat) : addr ptr i + 8#64 = addr ptr (i+1) := by
  simp only [addr,disp,Bits.ofNat,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc]

#print axioms write
#print axioms count
#print axioms next

end LeanExe.X86.Execution.Bulk
