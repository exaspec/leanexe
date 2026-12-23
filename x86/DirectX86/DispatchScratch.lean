module

public import DirectX86.DispatchTests

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {idx : Nat} {fd ptr len : UInt32}

theorem TransferRegs.after (input : TransferRegs s start idx fd ptr len a) {b : IntRegs}
    (same : Saved a b) (args : b.gpr.get .r8 = a.gpr.get .r8)
    (index : b.gpr.get .r9 = a.gpr.get .r9)
    (di : b.gpr.get .rdi = a.gpr.get .rdi) (si : b.gpr.get .rsi = a.gpr.get .rsi)
    (dx : b.gpr.get .rdx = a.gpr.get .rdx) : TransferRegs s start idx fd ptr len b :=
  ⟨input.toSaved.trans same, args.trans input.args, index.trans input.index, di.trans input.di,
   si.trans input.si, dx.trans input.dx⟩

abbrev safeRead (idx : Nat) (ptr len : UInt32) := idx ≠ 0 ∨ len = 0 ∨ 16 ≤ ptr.toNat

private theorem readOnly (code : HostCode X v) (rip : a.rip = pc base 0x9d)
    (input : TransferRegs s start idx fd ptr len a) (limit : idx ≤ 1) :
    Path X (fun b w => w = v ∧ TransferRegs s start idx fd ptr len b ∧
      b.rip = pc base (if idx = 0 then 0xe9 else 0xa6)) a v := by
  refine code.step (n := 7) rip (fun _ _ _ _ _ => testIndex ?_) (by decide +kernel)
  intro f z df
  refine choose (ip := 0xa4) (n := 2) code rfl .equal 0xe9 (idx = 0)
    (by decide +kernel) (by decide) ?_ ?_
  · change f.zf = true ↔ _
    rw [z, GPR.low, input.index]
    rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl <;> decide
  · exact .done ⟨rfl, input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans input.direction))
      rfl rfl rfl rfl rfl, rfl⟩

theorem checkScratch (code : HostCode X v) (rip : a.rip = pc base 0x8e)
    (input : TransferRegs s start idx fd ptr len a) (limit : idx ≤ 1) :
    Path X (fun b w => w = v ∧ TransferRegs s start idx fd ptr len b ∧
      b.rip = pc base (if safeRead idx ptr len then 0xa6 else 0xe9)) a v := by
  have si : GPR.low a.gpr .rsi = ptr.toBitVec := by simp [GPR.low, input.si, widen]
  have dx : GPR.low a.gpr .rdx = len.toBitVec := by simp [GPR.low, input.dx, widen]
  refine code.step (n := 2) rip (fun _ _ _ _ _ => GPR.test32 .rdx ?_) (by decide +kernel)
  intro f z df
  rw [dx] at z
  refine code.step (off := 0x90) (n := 3) rfl (fun _ _ _ _ _ =>
    GPR.setcc .rcx .notEqual ?_) (by decide +kernel)
  refine code.step (off := 0x93) (n := 3) rfl (fun _ _ _ _ _ =>
    GPR.cmp32 .rsi 15 ?_) (by decide +kernel)
  refine code.step (off := 0x96) (n := 3) rfl (fun _ _ _ _ _ =>
    GPR.setcc .rax .belowOrEqual ?_) (by decide +kernel)
  refine code.step (off := 0x99) (n := 2) rfl (fun _ _ _ _ _ => testByte ?_) (by decide +kernel)
  intro g flag dg
  have zero : g.zf = true ↔ len = 0 ∨ 16 ≤ ptr.toNat := by
    change g.zf = (((Bits.splice (a.gpr.get .rcx) 0
        (Bits.ofBool 8 (Cond.notEqual.holds f))).setWidth 8 &&&
      (Bits.splice (a.gpr.get .rax) 0 (Bits.ofBool 8 (Cond.belowOrEqual.holds
        (compareFlags (GPR.low a.gpr .rsi) 15 f)))).setWidth 8) == 0#8) at flag
    rw [flag, si]
    exact smallRead z _ _
  refine code.branch (off := 0x9b) (n := 2) rfl .equal 0xa6
    (by decide +kernel) (by decide) ?_ ?_
  · intro taken
    rw [ite_eq_left (show safeRead idx ptr len from .inr (zero.mp taken))]
    exact .done ⟨rfl, input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (dg.trans (df.trans input.direction)))
      rfl rfl rfl rfl rfl, rfl⟩
  · intro skip
    have bad : ¬(len = 0 ∨ 16 ≤ ptr.toNat) :=
      fun h => Bool.noConfusion ((zero.mpr h).symm.trans skip)
    have dest : (if safeRead idx ptr len then 0xa6 else 0xe9 : Nat) =
        (if idx = 0 then 0xe9 else 0xa6) := by
      by_cases n : idx = 0 <;> simp only [safeRead, n, ne_eq, bad, or_false, ↓reduceIte,
        not_true_eq_false, not_false_eq_true]
    rw [dest]
    exact readOnly code rfl (input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (dg.trans (df.trans input.direction)))
      rfl rfl rfl rfl rfl) limit

#print axioms checkScratch

end LeanExe.X86.StaticSum
