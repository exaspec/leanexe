module

public import DirectX86.LocalPath
public import DirectX86.StaticLayout

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.User.Linux X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop

set_option maxRecDepth 8192

abbrev HostCode (X : Setting) (v : MachineView) := CodeAt X v base hostText

def KernelEntry (X : Setting) (a : IntRegs) (v : MachineView) (next : U64) : Prop :=
  Fetches (fun _ _ _ => true) X.config X.footprint a v [0x0f, 0x05] (.far .syscall) next

def Exits (X : Setting) (status : Bits 32) (a : IntRegs) (v : MachineView) : Prop :=
  KernelEntry X a v (pc base 0x137) ∧ a.gpr.get .rax = 60 ∧
    a.gpr.get .rdi = status.setWidth 64

def ExitFrom (X : Setting) (v : MachineView) (status : Bits 32) (a : IntRegs) (w : MachineView) :=
  w = v ∧ Exits X status a w

def processStatus (rc status : Bits 32) : Bits 32 :=
  if rc = 256 then status else if rc = 0 then 0 else 126

variable {X : Setting} {a : IntRegs} {v : MachineView} {rc status : Bits 32}

private theorem doExit (code : HostCode X v) (rip : a.rip = pc base 0x130)
    (arg : a.gpr.get .rdi = status.setWidth 64) : Path X (ExitFrom X v status) a v := by
  refine code.step (n := 5) rip (fun _ _ _ _ _ =>
    setImm (g := .rax) (n := 60) ?_) (by decide +kernel)
  refine .done ⟨rfl, ?_, rfl, arg⟩
  exact code.fetch (off := 0x135) (n := 2) (op := .far .syscall) rfl (by decide +kernel)

private theorem normalOrFault (code : HostCode X v) (rip : a.rip = pc base 0x11d)
    (ret : GPR.low a.gpr .rax = rc) :
    Path X (ExitFrom X v (if rc = 0 then 0 else 126)) a v := by
  refine code.step (n := 2) rip (fun _ _ _ _ _ => GPR.mov32 .rdi .rax ?_) (by decide +kernel)
  refine code.step (off := 0x11f) (n := 2) rfl
    (fun _ _ _ _ _ => GPR.test32 .rax ?_) (by decide +kernel)
  intro f z _
  change f.zf = (GPR.low a.gpr .rax == 0) at z
  rw [ret] at z
  refine code.branch (off := 0x121) (n := 2) rfl .equal 0x130
    (by decide +kernel) (by decide) ?_ ?_
  · intro yes
    have zero : rc = 0 := beq_iff_eq.mp (z.symm.trans (show f.zf = true from yes))
    rw [ite_eq_left zero]
    exact doExit code rfl (congrArg (fun w : Bits 32 => w.setWidth 64) (ret.trans zero))
  · intro no
    have fault : rc ≠ 0 := by
      intro eq
      rw [eq, beq_self_eq_true] at z
      exact Bool.noConfusion (z.symm.trans no)
    rw [ite_eq_right fault]
    refine code.step (off := 0x123) (n := 5) rfl
      (fun _ _ _ _ _ => setImm (g := .rdi) (n := 126) ?_) (by decide +kernel)
    refine code.jump (off := 0x128) (n := 2) rfl 0x130
      (by decide +kernel) (by decide) ?_
    exact doExit code rfl rfl

theorem finish (code : HostCode X v) (rip : a.rip = pc base 0x116)
    (ret : GPR.low a.gpr .rax = rc)
    (saved : rc = 256 → PointsTo v.kernel.space X.footprint v.mem .read exitWord status.toBytes) :
    Path X (ExitFrom X v (processStatus rc status)) a v := by
  refine code.step (n := 5) rip (fun _ _ _ _ _ => GPR.cmp32 .rax 256 ?_) (by decide +kernel)
  refine code.branch (off := 0x11b) (n := 2) rfl .equal 0x12a
    (by decide +kernel) (by decide) ?_ ?_
  · intro yes
    have exited : rc = 256 := ret.symm.trans ((GPR.cmpEq _ _ _).mp yes)
    rw [processStatus, ite_eq_left exited]
    refine code.step (off := 0x12a) (n := 6) rfl (fun _ _ _ plain rs =>
      Memory.read32 (base := none) (d := 0x19480) (dst := .rdi)
        (p := 0x41a5b0) plain rs rfl (by decide) (by decide) (saved exited) ?_) (by decide +kernel)
    exact doExit code rfl rfl
  · intro no
    have other : rc ≠ 256 := by
      intro eq
      exact Bool.noConfusion (((GPR.cmpEq _ _ a.flags).mpr (ret.trans eq)).symm.trans no)
    rw [processStatus, ite_eq_right other]
    exact normalOrFault code rfl ret

#print axioms finish

end LeanExe.X86.StaticSum
