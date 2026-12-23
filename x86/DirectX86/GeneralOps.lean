module

public import DirectX86.FrameAdjust
public import DirectX86.Bounds

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv
namespace LeanExe.X86.GPR
open Native

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
  {src dst : Gpr}

def low (t : Table Gpr U64) (g : Gpr) : Bits 32 := (t.get g).setWidth 32

theorem mov32 (dst src : Gpr) (k : Q (a.set dst ((low a.gpr src).setWidth 64)) x.mem) :
    s.Computes (.move (.mov .b32 (.reg (.low dst) (.reg (.low src))))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem cmp32 (src : Gpr) (v : Bits 32)
    (k : Q { a with flags := compareFlags (low a.gpr src) v a.flags } x.mem) :
    s.Computes (.arithmetic (.cmp .b32 (.reg (.low src) (.imm v)))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem cmp64 (src : Gpr) (v : U64)
    (k : Q { a with flags := compareFlags (a.gpr.get src) v a.flags } x.mem) :
    s.Computes (.arithmetic (.cmp .b64 (.reg (.low src) (.imm v)))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem cmpEq {n} (a b : Bits n) (f : Flags) :
    (compareFlags a b f).zf = true ↔ a = b := by
  change (a - b == 0#n) = true ↔ _
  rw [beq_iff_eq]
  exact ⟨fun h => by simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using congrArg (· + b) h, by rintro rfl; simp⟩

theorem below32 (x y : Bits 32) (f : Flags) :
    (compareFlags x y f).cf = true ↔ x.toNat < y.toNat := by
  unfold Bits.toNat
  change BitVec.msb ((~~~x &&& y) ||| ((~~~x ||| y) &&& (x-y))) = true ↔ _
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.msb_eq_false_iff_two_mul_lt] at hx hy ⊢ <;>
    omega

theorem le32 (x y : Bits 32) (f : Flags) :
    Cond.belowOrEqual.holds (compareFlags x y f) = true ↔ x.toNat ≤ y.toNat := by
  change ((_ || _) = true) ↔ _
  rw [Bool.or_eq_true, below32, cmpEq, ← BitVec.toNat_inj]
  unfold Bits.toNat
  omega

theorem setcc (dst : Gpr) (cond : Cond)
    (k : Q (a.set dst (Bits.splice (a.gpr.get dst) 0 (Bits.ofBool 8 (cond.holds a.flags)))) x.mem) :
    s.Computes (.bitOps (.setcc cond (.reg (.low dst)))) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem add64 (dst src : Gpr) :
    SetsKeepingDF (User.alu .add .b64 dst src) dst (fun t => t.get dst + t.get src) := by
  rintro _ _ _ _ k r _ rfl
  refine ⟨rfl, _, rfl, k _ ?_⟩ <;> rfl

def aluImm (op : AluOp) (g : Gpr) (n : U64) : Instr :=
  .arithmetic (.alu op .b64 (.inPlace (.reg (.low g) (.imm n))) .set)

theorem aluImmDF (op : AluOp) (g : Gpr) (n : U64) :
    SetsKeepingDF (aluImm op g n) g (fun t => op.apply (t.get g) n) := by
  rintro _ _ _ _ k r _ rfl
  cases op
  case add | sub => refine ⟨rfl, _, rfl, k _ ?_⟩ <;> rfl
  all_goals
    refine ⟨trivial, fun free _ => ?_⟩
    cases free
    · refine ⟨rfl, _, rfl, k _ ?_⟩ <;> rfl
    · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_⟩⟩ <;> rfl

theorem dec32 (g : Gpr) :
    SetsKeepingDF (.arithmetic (.unary .dec .b32 (.inPlace (.reg (.low g))) .set)) g
      (fun t => (low t g - 1).setWidth 64) := by
  rintro _ _ _ _ k r _ rfl
  refine ⟨rfl, _, rfl, k _ ?_⟩ <;> rfl

theorem shift16 (g : Gpr) :
    SetsKeepingDF (.shift (.shift .shl .b64 (.inPlace (.reg (.low g))) (.imm 16) .set)) g
      (fun t => t.get g <<< 16) := by
  rintro _ _ _ _ k r _ rfl
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_⟩ <;> rfl
  · refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_⟩⟩⟩ <;> rfl

theorem xor32 (g : Gpr) : SetsKeepingDF (User.alu .xor .b32 g g) g (fun _ => 0) := by
  rintro _ _ _ _ k r _ rfl
  have eq : ((low r.gpr g ^^^ low r.gpr g).setWidth 64) = 0 := by simp
  rw [← eq] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_⟩ <;> rfl
  · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_⟩⟩ <;> rfl

theorem test32 (g : Gpr)
    (k : ∀ f : Flags, f.zf = (low a.gpr g == 0#32) → f.df = a.flags.df →
      Q {a with flags := f} x.mem) :
    s.Computes (.arithmetic (.test .b32 (.reg (.low g)) (.reg (.low g)))) a x Q := by
  rintro r _ rfl
  rw [← BitVec.and_self (x := low _ g)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_ ?_⟩ <;> rfl
  · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_ ?_⟩⟩ <;> rfl

theorem testSign (g : Gpr)
    (k : ∀ f : Flags, f.sf = (a.gpr.get g).msb → f.df = a.flags.df →
      Q {a with flags := f} x.mem) :
    s.Computes (User.testSelf g) a x Q := by
  rintro r _ rfl
  rw [← BitVec.and_self (x := Table.get _ g)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_ ?_⟩ <;> rfl
  · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_ ?_⟩⟩ <;> rfl

#print axioms le32
#print axioms aluImmDF
#print axioms xor32

end LeanExe.X86.GPR
