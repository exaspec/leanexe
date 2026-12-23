module

public import DirectX86.WordTail

@[expose] public section

namespace LeanExe.X86.Execution.Bulk
open _root_.X86 X86.User X86.Insn X86.User.WpEnv X86.Demo Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {X : Setting} {im : Native.Image} {base p i j n len m k : Nat}
    {ws arr : Words} {src dst : U64} {a b : IntRegs} {v w : MachineView}
    {x : UInt64}

def EndAt (X : Setting) (im : Native.Image) (base : Nat) (dst : U64) (m : Nat)
    (us : Words) (finish last : Nat) (a : IntRegs) (v : MachineView)
    (b : IntRegs) (w : MachineView) :=
  b.rip = pc base finish ∧ b.gpr.get .rdi = addr dst last ∧
  Still a b ∧ b.flags.df = a.flags.df ∧ Cells X base (text im) dst m us w ∧
  Outside X dst m v w

theorem fill (code : Iteration im p 0)
    (data : Cells X base (text im) dst m ws v)
    (rip : a.rip = pc base p) (ptr : a.gpr.get .rdi = addr dst i)
    (zero : a.gpr.get .rax = 0)
    (cx : a.gpr.get .rcx = BitVec.ofNat 64 (n+1))
    (small : n+1 < 2^32) (room : i+(n+1) ≤ m) :
    Reaches X (EndAt X im base dst m (zeroed ws i (n+1)) (p+11) (i+(n+1)) a v)
      (4*(n+1)) a v := by
  induction n generalizing a v ws i
  all_goals
    rw [← zeroed_step,Nat.mul_succ]
    refine (code.finish data rip ptr (x := 0) zero (by omega) cx small).bind ?_
    rintro b w ⟨here,df,regs,stored,wrote⟩
    have keep : Still a b := by
      rintro g (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [regs,Table.get_set]
    have di : b.gpr.get .rdi = addr dst (i+1) := by simp [regs,Table.get_set]
  case zero =>
    have empty : zeroed (put ws i 0) (i+1) 0 = put ws i 0 := by
      funext j
      simp [zeroed]
    rw [empty,Reaches]
    exact ⟨here,di,keep,df,stored,wrote⟩
  case succ n ih =>
    rw [ite_eq_right (Nat.succ_ne_zero _)] at here
    have z : b.gpr.get .rax = 0 := by simp [regs,Table.get_set,zero]
    refine (ih stored here di z (by simp [regs,Table.get_set]) (by omega) (by omega)).mono ?_
    rintro c u ⟨endAt,ptr',more,df',mem,rest⟩
    exact ⟨endAt,by rw [← Nat.add_assoc i, Nat.add_right_comm i (n+1) 1]; exact ptr',
      keep.trans more,df'.trans df,mem,wrote.trans rest⟩

#print axioms fill

end LeanExe.X86.Execution.Bulk
