module

public import DirectX86.DispatchHead

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

structure IOArgs (s : Site) (start : IntRegs) (idx : Nat) (fd : UInt32)
    (a : IntRegs) : Prop extends Saved start a where
  inst : a.gpr.get .rcx = s.instancePtr.base
  args : a.gpr.get .r8 = s.vector
  index : a.gpr.get .r9 = Bits.ofNat 64 idx
  di : a.gpr.get .rdi = fd.toBitVec.setWidth 64

abbrev validFd (idx : Nat) (fd : UInt32) : Prop :=
  if idx = 0 then fd = 0 else fd = 1 ∨ fd = 2

def atIO (s : Site) (start : IntRegs) (v : MachineView) (idx : Nat) (fd : UInt32)
    (off : Nat) (b : IntRegs) (w : MachineView) :=
  w = v ∧ b.rip = pc base off ∧ IOArgs s start idx fd b

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {idx : Nat} {fd : UInt32}

theorem IOArgs.after (input : IOArgs s start idx fd a) {b : IntRegs}
    (same : Saved a b) (inst : b.gpr.get .rcx = a.gpr.get .rcx)
    (args : b.gpr.get .r8 = a.gpr.get .r8) (index : b.gpr.get .r9 = a.gpr.get .r9)
    (di : b.gpr.get .rdi = a.gpr.get .rdi) : IOArgs s start idx fd b :=
  ⟨input.toSaved.trans same, inst.trans input.inst, args.trans input.args,
   index.trans input.index, di.trans input.di⟩

private theorem stdoutOrStderr (x : UInt32) :
    (x.toBitVec - 1#32).toNat ≤ 1 ↔ x = 1 ∨ x = 2 := by
  simp only [← UInt32.toNat_inj, BitVec.toNat_sub, UInt32.toNat_toBitVec, BitVec.toNat_ofNat]
  change (2^32 - 1 + x.toNat) % 2^32 ≤ 1 ↔ x.toNat = 1 ∨ x.toNat = 2
  have := x.toNat_lt
  omega

private theorem writeFD (code : HostCode X v) (rip : a.rip = pc base 0x42)
    (input : IOArgs s start idx fd a) (ax : GPR.low a.gpr .rax = fd.toBitVec) :
    Path X (atIO s start v idx fd (if fd = 1 ∨ fd = 2 then 0x4d else 0xe3)) a v := by
  refine code.set (n := 2) rip (GPR.dec32 .rax) (by decide +kernel) ?_
  intro f df
  refine code.step (off := 0x44) (n := 3) rfl (fun _ _ _ _ _ =>
    GPR.cmp32 .rax 1 ?_) (by decide +kernel)
  refine choose (ip := 0x47) (n := 6) code rfl .above 0xe3 (¬(fd = 1 ∨ fd = 2))
    (by decide +kernel) (by decide) ?_ ?_
  · let x : Bits 32 := ((GPR.low a.gpr .rax - 1).setWidth 64).setWidth 32
    change (!Cond.belowOrEqual.holds (compareFlags x 1 f)) = true ↔ _
    have le : Cond.belowOrEqual.holds (compareFlags x 1 f) = true ↔ fd = 1 ∨ fd = 2 := by
      rw [GPR.le32, show x = fd.toBitVec - 1 from by simp [x, ax]]
      exact stdoutOrStderr fd
    rw [← le]
    cases Cond.belowOrEqual.holds (compareFlags x 1 f) <;> decide
  · refine .done ⟨rfl, ?_, input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans input.direction)) rfl rfl rfl rfl⟩
    change pc base (if ¬(fd = 1 ∨ fd = 2) then 0xe3 else 0x4d) = _
    rw [ite_not]

private theorem readFD (code : HostCode X v) (rip : a.rip = pc base 0x39)
    (input : IOArgs s start idx fd a) (ax : GPR.low a.gpr .rax = fd.toBitVec) :
    Path X (atIO s start v idx fd (if fd = 0 then 0x4d else 0xe3)) a v := by
  refine code.step (n := 2) rip (fun _ _ _ _ _ => GPR.test32 .rax ?_) (by decide +kernel)
  intro f z df
  have eq : f.zf = true ↔ fd = 0 := by
    rw [z, ax, beq_iff_eq, ← UInt32.toNat_inj, ← BitVec.toNat_inj]
    rfl
  refine code.branch (off := 0x3b) (n := 2) rfl .equal 0x4d
    (by decide +kernel) (by decide) ?_ ?_
  · intro yes
    rw [ite_eq_left (eq.mp yes)]
    exact .done ⟨rfl, rfl, input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans input.direction)) rfl rfl rfl rfl⟩
  · intro no
    rw [ite_eq_right (show fd ≠ 0 from fun h => Bool.noConfusion ((eq.mpr h).symm.trans no))]
    refine code.jump (off := 0x3d) (n := 5) rfl 0xe3 (by decide +kernel) (by decide) ?_
    exact .done ⟨rfl, rfl, input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans input.direction)) rfl rfl rfl rfl⟩

theorem checkFD (code : HostCode X v) (input : Head s start idx fd a) (limit : idx ≤ 1) :
    Path X (atIO s start v idx fd (if validFd idx fd then 0x4d else 0xe3)) a v := by
  have io : IOArgs s start idx fd a := ⟨input.toSaved, input.inst, input.args, input.index, input.di⟩
  have begin := input.pc
  rw [headPC, ite_eq_left (show idx ≠ 2 by omega)] at begin
  refine code.step (n := 4) begin (fun _ _ _ _ _ => GPR.cmp64 .rdx 1 ?_) (by decide +kernel)
  refine code.branch (off := 0x2e) (n := 6) rfl .above 0xe3
    (by decide +kernel) (by decide) ?_ ?_
  · intro taken
    have le : Cond.belowOrEqual.holds (compareFlags (a.gpr.get .rdx) 1 a.flags) = true := by
      change (_ || _) = true
      rw [Bool.or_eq_true, Budget.carry, GPR.cmpEq, ← BitVec.toNat_inj]
      change (a.gpr.get .rdx).toNat < 1 ∨ (a.gpr.get .rdx).toNat = 1
      rw [input.dx]
      omega
    exact False.elim (by
      change (!Cond.belowOrEqual.holds (compareFlags (a.gpr.get .rdx) 1 a.flags)) = true at taken
      rw [le] at taken
      contradiction)
  intro _
  refine code.step (off := 0x34) (n := 3) rfl (fun _ _ _ _ _ =>
    testDF (g := .rdx) ?_) (by decide +kernel)
  intro f z df
  have eq : f.zf = true ↔ idx = 0 := by
    change f.zf = (a.gpr.get .rdx == 0#64) at z
    rw [z, beq_iff_eq, ← BitVec.toNat_inj, ← input.dx]
    rfl
  refine code.branch (off := 0x37) (n := 2) rfl .notEqual 0x42
    (by decide +kernel) (by decide) ?_ ?_
  · intro taken
    have ne : idx ≠ 0 := by
      intro h
      change (!f.zf) = true at taken
      simp [eq.mpr h] at taken
    simp only [validFd, ne, ↓reduceIte]
    exact writeFD code rfl (io.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans input.direction)) rfl rfl rfl rfl) input.ax
  · intro skip
    change (!f.zf) = false at skip
    have zero := eq.mp (by simpa using skip)
    have ok : validFd idx fd ↔ fd = 0 := by simp [validFd, zero]
    simp only [ok]
    exact readFD code rfl (io.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans input.direction)) rfl rfl rfl rfl) input.ax

#print axioms checkFD

end LeanExe.X86.StaticSum
