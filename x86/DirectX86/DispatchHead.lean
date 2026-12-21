module

public import DirectX86.DispatchReturn

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {X : Setting} {s : Site} {a : IntRegs} {v : MachineView} {idx : Nat}
    {ptr : U64} {value : UInt32}

theorem choose {ip n : Nat} {P : IntRegs → MachineView → Prop}
    (code : HostCode X v) (rip : a.rip = pc base ip)
    (cond : Cond) (dest : Nat) (test : Prop) [Decidable test]
    (enc : Slot.matchesOp hostText ip n (.branch (.jcc cond .b64
      (pc base dest - pc base (ip+n)))) = true)
    (low : (pc base dest).toNat < 2^47)
    (decision : cond.holds a.flags = true ↔ test)
    (k : Path X P {a with rip := pc base (if test then dest else ip+n)} v) :
    Path X P a v := by
  refine code.branch rip cond dest enc low ?_ ?_
  · intro yes
    rwa [ite_eq_left (decision.mp yes)] at k
  · intro no
    have skip : ¬test := fun h => Bool.noConfusion ((decision.mpr h).symm.trans no)
    rwa [ite_eq_right skip] at k

theorem cmp_ne {n} (x y : Bits n) (f : Flags) :
    Cond.notEqual.holds (compareFlags x y f) = true ↔ x ≠ y := by
  change (!(compareFlags x y f).zf) = true ↔ _
  rw [ne_eq, ← GPR.cmpEq x y f]
  cases (compareFlags x y f).zf <;> decide

def headPC (idx : Nat) := if idx ≠ 2 then 0x2a else 0x14

structure Head (s : Site) (start : IntRegs) (idx : Nat) (value : UInt32)
    (a : IntRegs) : Prop extends Saved start a where
  pc : a.rip = Dispatch.pc base (headPC idx)
  inst : a.gpr.get .rcx = s.instancePtr.base
  args : a.gpr.get .r8 = s.vector
  index : a.gpr.get .r9 = Bits.ofNat 64 idx
  di : a.gpr.get .rdi = value.toBitVec.setWidth 64
  ax : GPR.low a.gpr .rax = value.toBitVec
  dx : (a.gpr.get .rdx).toNat = idx

theorem first (code : HostCode X v) (rip : a.rip = pc base 0)
    (inst : a.gpr.get .rdi = s.instancePtr.base) (args : a.gpr.get .rsi = s.vector)
    (index : (a.gpr.get .rdx).toNat = idx) (df : a.flags.df = false)
    (low : s.vector.toNat + 8 ≤ 2^47) (al : s.vector.toNat % 8 = 0)
    (slot : PointsTo v.kernel.space X.footprint v.mem .read s.vector.toNat ptr.toBytes)
    (lo : ptr.setWidth 32 = value.toBitVec) :
    Path X (fun b w => w = v ∧ Head s a idx value b) a v := by
  have sel : (a.gpr.get .rdx ≠ 2) ↔ idx ≠ 2 := by
    rw [← index, ne_eq, ← BitVec.toNat_inj]
    rfl
  have dx : a.gpr.get .rdx = Bits.ofNat 64 idx := by
    rw [← index]
    simp [Bits.ofNat, Bits.toNat]
  have loc : Memory.atBase {a with rip := pc base 3} (some .rsi) + 0 = s.vector := by
    change a.gpr.get .rsi + 0#64 = _
    rwa [BitVec.add_zero]
  refine code.step (n := 3) rip (fun _ _ _ plain rs =>
    Memory.read64 (base := some .rsi) (d := 0) (dst := .rax) (p := s.vector)
      plain rs loc low al slot ?_) (by decide +kernel)
  refine code.step (off := 3) (n := 3) rfl (fun _ _ _ _ _ =>
    Computes.movReg (g := .rcx) (src := .rdi) ?_) (by decide +kernel)
  refine code.step (off := 6) (n := 3) rfl (fun _ _ _ _ _ =>
    Computes.movReg (g := .r8) (src := .rsi) ?_) (by decide +kernel)
  refine code.step (off := 9) (n := 3) rfl (fun _ _ _ _ _ =>
    Computes.movReg (g := .r9) (src := .rdx) ?_) (by decide +kernel)
  refine code.step (off := 12) (n := 2) rfl (fun _ _ _ _ _ =>
    GPR.mov32 .rdi .rax ?_) (by decide +kernel)
  refine code.step (off := 14) (n := 4) rfl (fun _ _ _ _ _ =>
    GPR.cmp64 .rdx 2 ?_) (by decide +kernel)
  refine choose (ip := 0x12) (n := 2) code rfl .notEqual 0x2a (idx ≠ 2)
    (by decide +kernel) (by decide) ((cmp_ne (a.gpr.get .rdx) 2 a.flags).trans sel) ?_
  exact .done ⟨rfl, .of_eq rfl rfl rfl rfl rfl rfl rfl df, rfl, inst, args, dx,
    congrArg (fun x : Bits 32 => x.setWidth 64) lo, lo, index⟩

#print axioms first

end LeanExe.X86.StaticSum
