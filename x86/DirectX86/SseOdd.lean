module

public import DirectX86.SseHalf
public import DirectX86.SseGpr
public import DirectX86.WordDF

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

def maskC : Instr :=
  .arithmetic (.alu .and .b32 (.inPlace (.reg (.low .rcx) (.imm 1))) .set)

def halfA : Instr :=
  .shift (.shift .shr .b64 (.inPlace (.reg (.low .rax))) (.imm 1) .set)

theorem maskDF : SetsKeepingDF maskC .rcx (fun t => bit (t.get .rcx)) := by
  rintro _ _ _ _ k r _ rfl
  refine ⟨trivial,fun free _ => ?_⟩
  cases free
  · refine ⟨rfl,_,rfl,k _ ?_⟩
    rfl
  · refine ⟨trivial,fun _ _ => ⟨rfl,_,rfl,k _ ?_⟩⟩
    rfl

theorem halfDF : SetsKeepingDF halfA .rax (fun t => t.get .rax >>> 1) := by
  rintro _ _ _ _ k r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  exact .bind (.done rfl (.bind (.done rfl (undefineDF fun _ df => ⟨rfl, _, rfl, k _ df⟩))))

theorem odd_nat (n : Nat) : (n / 2 ||| n % 2) = halfOdd n := by
  have h : (n/2 ||| n%2) / 2 = n/4 := by
    rw [Nat.or_div_two,show n%2/2 = 0 by omega,Nat.or_zero]
    omega
  have m : (n/2 ||| n%2) % 2 = 1 ↔ n/2%2 = 1 ∨ n%2%2 = 1 := Nat.or_mod_two_eq_one
  unfold halfOdd
  simp only [beq_iff_eq]
  split <;> omega

theorem bit_nat (v : U64) : (bit v).toNat = v.toNat % 2 := by
  simp [bit,Bits.zext,Bits.toNat,BitVec.toNat_and]

def odd (v : U64) : U64 := (v >>> 1) ||| bit v

theorem odd_correct (v : U64) : (odd v).toNat = halfOdd v.toNat := by
  rw [← odd_nat,odd]
  have h := bit_nat v
  unfold Bits.toNat at *
  rw [BitVec.toNat_or,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,h]

#print axioms odd_correct
#print axioms halfDF
#print axioms maskDF

end LeanExe.X86.Execution.SSE
