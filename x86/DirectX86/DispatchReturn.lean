module

public import DirectX86.StaticReady
public import DirectX86.Regions

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

structure Saved (start a : IntRegs) : Prop where
  sp : a.gpr.get .rsp = start.gpr.get .rsp
  regs : Slot.Retains start a
  i : a.gpr.get .r12 = start.gpr.get .r12
  v : a.gpr.get .r13 = start.gpr.get .r13
  direction : a.flags.df = false

structure Resumed (s : Site) (start : IntRegs) (status : Bits 32) (final : MachineView)
    (a : IntRegs) (v : MachineView) : Prop where
  atPC : a.rip = s.returnTo
  sp : (a.gpr.get .rsp).toNat = s.stackTop
  rc : GPR.low a.gpr .rax = status
  regs : Slot.Retains start a
  i : a.gpr.get .r12 = start.gpr.get .r12
  ptr : a.gpr.get .r13 = start.gpr.get .r13
  direction : a.flags.df = false
  view : v = final

structure Resume (X : Setting) (s : Site) (start : IntRegs) (v : MachineView) : Prop where
  rsp : (start.gpr.get .rsp).toNat + 8 = s.stackTop
  low : s.stackTop < 2^47
  align : s.stackTop % 16 = 0
  target : s.returnTo.toNat < 2^47
  saved : PointsTo v.kernel.space X.footprint v.mem .read (s.stackTop-8) s.returnTo.toBytes
  code : HostCode X v

variable {X : Setting} {s : Site} {start a b : IntRegs} {v w : MachineView} {rc : Bits 32}

theorem Saved.trans (h : Saved start a) (k : Saved a b) : Saved start b :=
  ⟨k.sp.trans h.sp, h.regs.trans k.regs, k.i.trans h.i, k.v.trans h.v, k.direction⟩

theorem Saved.of_eq (sp : b.gpr.get .rsp = a.gpr.get .rsp)
    (bx : b.gpr.get .rbx = a.gpr.get .rbx) (bp : b.gpr.get .rbp = a.gpr.get .rbp)
    (p : b.gpr.get .r12 = a.gpr.get .r12) (q : b.gpr.get .r13 = a.gpr.get .r13)
    (u : b.gpr.get .r14 = a.gpr.get .r14) (t : b.gpr.get .r15 = a.gpr.get .r15)
    (df : b.flags.df = false) : Saved a b :=
  ⟨sp, by rintro _ (rfl|rfl|rfl|rfl); exact bx; exact bp; exact u; exact t, p, q, df⟩

theorem Resume.after {P : Nat → Prop} (ret : Resume X s start v)
    (changed : Writes X P v w) (stack : clear P ⟨s.stackTop-8, 8⟩)
    (text : clear P ⟨base, hostText.length⟩) : Resume X s start w :=
  {ret with saved := changed.keep ret.saved stack, code :=
    ⟨changed.keep ret.code.held text, ret.code.low⟩}

theorem Resume.run {off : Nat} (ret : Resume X s start v) (rip : a.rip = pc base off)
    (enc : Slot.matchesOp hostText off 1 Runtime.ret = true) (same : Saved start a)
    (value : GPR.low a.gpr .rax = rc) : Path X (Resumed s start rc v) a v := by
  let p := start.gpr.get .rsp
  have top : p.toNat + 8 = s.stackTop := ret.rsp
  have align := ret.align
  have limit := ret.low
  have held : PointsTo v.kernel.space X.footprint v.mem .read p.toNat s.returnTo.toBytes := by
    rw [show p.toNat = s.stackTop-8 by omega]
    exact ret.saved
  have sp : (p + 8#64).toNat = s.stackTop := by
    unfold Bits.toNat at top ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ret.code.step (n := 1) rip (fun _ _ _ plain rs =>
    Runtime.nearReturn (sp := p) plain rs (by omega) (by omega) same.sp held ret.target ?_) enc
  refine .done ⟨rfl, sp, value, ?_, same.i, same.v, same.direction, rfl⟩
  rintro g (rfl|rfl|rfl|rfl)
  all_goals exact same.regs _ (by simp [Slot.Protected])

def faultPC (err : Bits 32) := if err = 5 then 0xe3 else 0xe9

theorem Resume.reject (ret : Resume X s start v)
    (rip : a.rip = pc base (faultPC rc)) (error : rc = 5 ∨ rc = 2)
    (same : Saved start a) : Path X (Resumed s start rc v) a v := by
  rcases error with rfl | rfl
  · refine ret.code.step (n := 5) rip (fun _ _ _ _ _ =>
      setImm (g := .rax) (n := 5) ?_) (by decide +kernel)
    exact ret.run (off := 0xe8) rfl (by decide +kernel)
      (same.trans (.of_eq rfl rfl rfl rfl rfl rfl rfl same.direction)) rfl
  · refine ret.code.step (n := 5) rip (fun _ _ _ _ _ =>
      setImm (g := .rax) (n := 2) ?_) (by decide +kernel)
    exact ret.run (off := 0xee) rfl (by decide +kernel)
      (same.trans (.of_eq rfl rfl rfl rfl rfl rfl rfl same.direction)) rfl

#print axioms Resume.run
#print axioms Resume.reject

end LeanExe.X86.StaticSum
