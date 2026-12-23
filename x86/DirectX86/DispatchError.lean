module

public import DirectX86.DispatchResult

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

def countOf (r : U64) : UInt32 :=
  if r.msb then 4294967295 else UInt32.ofBitVec (r.setWidth 32)

def errorOf (r : U64) : UInt32 :=
  if r.msb then if r = -28 then 51 else 29 else 0

structure Classified (s : Site) (start : IntRegs) (r : U64)
    (a : IntRegs) : Prop extends Saved start a where
  ip : a.rip = pc base 0xd7
  args : a.gpr.get .r8 = s.vector
  ax : GPR.low a.gpr .rax = (countOf r).toBitVec
  dx : a.gpr.get .rdx = widen (errorOf r)

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView} {r : U64}

private theorem failed (code : HostCode X v) (rip : a.rip = pc base 0xd3)
    (same : Saved start a) (args : a.gpr.get .r8 = s.vector) (sign : r.msb = true)
    (dx : a.gpr.get .rdx = widen (errorOf r)) :
    Path X (fun b w => w = v ∧ Classified s start r b) a v := by
  refine code.set (n := 4) rip (GPR.aluImmDF .or .rax (-1)) (by decide +kernel) ?_
  intro f df
  refine .done ⟨rfl, ⟨same.trans (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans same.direction)),
    rfl, args, ?_, dx⟩⟩
  change (a.gpr.get .rax ||| -1#64).setWidth 32 = _
  rw [countOf, sign, ite_eq_left rfl, show -1#64 = BitVec.allOnes 64 by decide, BitVec.or_allOnes]
  rfl

private theorem classifyError (code : HostCode X v) (rip : a.rip = pc base 0xbd)
    (same : Saved start a) (args : a.gpr.get .r8 = s.vector)
    (ax : a.gpr.get .rax = r) (sign : r.msb = true) :
    Path X (fun b w => w = v ∧ Classified s start r b) a v := by
  refine code.step (n := 4) rip (fun _ _ _ _ _ => GPR.cmp64 .rax (-28) ?_) (by decide +kernel)
  have neq : Cond.notEqual.holds (compareFlags (a.gpr.get .rax) (-28) a.flags) = true ↔
      r ≠ -28 := by rw [cmp_ne, ax]
  refine code.branch (off := 0xc1) (n := 2) rfl .notEqual 0xce
    (by decide +kernel) (by decide) ?_ ?_
  · intro taken
    refine code.step (off := 0xce) (n := 5) rfl (fun _ _ _ _ _ =>
      setImm (g := .rdx) (n := 29) ?_) (by decide +kernel)
    refine failed code rfl (same.trans
      (.of_eq rfl rfl rfl rfl rfl rfl rfl same.direction)) args sign ?_
    rw [errorOf, ite_eq_left sign, ite_eq_right (neq.mp taken)]
    rfl
  · intro skip
    have noSpace : r = -28 := by
      by_contra h
      exact Bool.noConfusion ((neq.mpr h).symm.trans skip)
    refine code.step (off := 0xc3) (n := 5) rfl (fun _ _ _ _ _ =>
      setImm (g := .rdx) (n := 51) ?_) (by decide +kernel)
    refine code.jump (off := 0xc8) (n := 2) rfl 0xd3 (by decide +kernel) (by decide) ?_
    refine failed code rfl (same.trans
      (.of_eq rfl rfl rfl rfl rfl rfl rfl same.direction)) args sign ?_
    rw [errorOf, ite_eq_left sign, ite_eq_left noSpace]
    rfl

theorem classify (code : HostCode X v) (rip : a.rip = pc base 0xb8)
    (same : Saved start a) (args : a.gpr.get .r8 = s.vector) (ax : a.gpr.get .rax = r) :
    Path X (fun b w => w = v ∧ Classified s start r b) a v := by
  refine code.step (n := 3) rip (fun _ _ _ _ _ => GPR.testSign .rax ?_) (by decide +kernel)
  intro f sign df
  rw [ax] at sign
  refine code.branch (off := 0xbb) (n := 2) rfl .nonNegative 0xca
    (by decide +kernel) (by decide) ?_ ?_
  · intro taken
    change (!f.sf) = true at taken
    have success : r.msb = false := by simpa [sign] using taken
    refine code.set (off := 0xca) (n := 2) rfl (GPR.xor32 .rdx) (by decide +kernel) ?_
    intro _ dg
    refine code.jump (off := 0xcc) (n := 2) rfl 0xd7 (by decide +kernel) (by decide) ?_
    refine .done ⟨rfl, ⟨same.trans
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (dg.trans (df.trans same.direction))),
      rfl, args, ?_, ?_⟩⟩
    · rw [countOf, ite_eq_right (by simp [success])]
      exact congrArg (fun w : U64 => w.setWidth 32) ax
    · rw [errorOf, ite_eq_right (by simp [success])]
      rfl
  · intro skip
    change (!f.sf) = false at skip
    exact classifyError code rfl
      (same.trans (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans same.direction)))
      args ax (by simpa [sign] using skip)

#print axioms classify

end LeanExe.X86.StaticSum
