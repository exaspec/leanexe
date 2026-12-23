module

public import DirectX86.DispatchHead

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

def cleanStatus (value : UInt32) := if value.toNat ≤ 125 then value else 1
def recordExit (v : MachineView) (value : UInt32) :=
  putBytes v exitWord (Bits.toBytes (cleanStatus value).toBitVec)

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {old : Bits 32} {value : UInt32}

private theorem saveExit (code : HostCode X v) (rip : a.rip = pc base 0x1e)
    (status : a.gpr.get .rdi = (cleanStatus value).toBitVec.setWidth 64)
    (area : mapped X v exitWord old.toBytes) (same : Saved start a)
    (ret : Resume X s start (recordExit v value)) :
    Path X (Resumed s start 256 (recordExit v value)) a v := by
  have atStatus : Memory.atBase {a with rip := pc base 0x24} none + 0x1958c = 0x41a5b0 :=
    show pc base 0x24 + 0x1958c = 0x41a5b0 by decide +kernel
  have stored : (a.gpr.get .rdi).setWidth 32 = (cleanStatus value).toBitVec := by
    rw [status]
    simp
  refine code.step (n := 6) rip (fun _ _ _ plain rs =>
    Memory.write32 (base := none) (d := 0x1958c) (src := .rdi) (p := 0x41a5b0)
      plain rs atStatus (by decide) (by decide) (area .write (.inr rfl)) rfl ?_) (by decide +kernel)
  change Loop.Path X _ _ (putBytes v exitWord (Bits.toBytes ((a.gpr.get .rdi).setWidth 32)))
  rw [stored]
  refine ret.code.step (off := 0x24) (n := 5) rfl (fun _ _ _ _ _ =>
    setImm (g := .rax) (n := 256) ?_) (by decide +kernel)
  exact ret.run (off := 0x29) rfl (by decide +kernel)
    (same.trans (.of_eq rfl rfl rfl rfl rfl rfl rfl same.direction)) rfl

theorem procExit (code : HostCode X v) (input : Head s start 2 value a)
    (area : mapped X v exitWord old.toBytes) (ret : Resume X s start (recordExit v value)) :
    Path X (Resumed s start 256 (recordExit v value)) a v := by
  have valid : Cond.belowOrEqual.holds (compareFlags (GPR.low a.gpr .rax) 125 a.flags) =
      true ↔ value.toNat ≤ 125 := by
    rw [GPR.le32, input.ax]
    rfl
  refine code.step (off := 0x14) (n := 3) input.pc (fun _ _ _ _ _ =>
    GPR.cmp32 .rax 125 ?_) (by decide +kernel)
  refine code.branch (off := 0x17) (n := 2) rfl .belowOrEqual 0x1e
    (by decide +kernel) (by decide) ?_ ?_
  · intro yes
    refine saveExit code rfl ?_ area (input.toSaved.trans
      (.of_eq rfl rfl rfl rfl rfl rfl rfl input.direction)) ret
    rw [cleanStatus, ite_eq_left (valid.mp yes)]
    exact input.di
  · intro no
    have large : ¬value.toNat ≤ 125 :=
      fun h => Bool.noConfusion ((valid.mpr h).symm.trans no)
    refine code.step (off := 0x19) (n := 5) rfl (fun _ _ _ _ _ =>
      setImm (g := .rdi) (n := 1) ?_) (by decide +kernel)
    refine saveExit code rfl ?_ area (input.toSaved.trans
      (.of_eq rfl rfl rfl rfl rfl rfl rfl input.direction)) ret
    rw [cleanStatus, ite_eq_right large]
    rfl

#print axioms procExit

end LeanExe.X86.StaticSum
