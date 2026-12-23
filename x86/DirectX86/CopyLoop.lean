module

public import DirectX86.WordLoop

@[expose] public section

namespace LeanExe.X86.Execution.Bulk
open _root_.X86 X86.User X86.Insn X86.User.WpEnv X86.Demo Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {X : Setting} {im : Native.Image} {base p i j n len m k : Nat}
    {ws arr : Words} {src dst : U64} {a b : IntRegs} {v w : MachineView}
    {x : UInt64}

theorem copySuffix (read : Slice im p pull) (write : Iteration im p 7)
    (data : Cells X base (text im) dst m (Copy.placed ws arr i) v)
    (source : Cells X base (text im) src len arr v)
    (apart : src.toNat + 8*len ≤ dst.toNat ∨ dst.toNat + 8*m ≤ src.toNat)
    (rip : a.rip = pc base p)
    (si : a.gpr.get .rsi = addr src i) (di : a.gpr.get .rdi = addr dst i)
    (cx : a.gpr.get .rcx = BitVec.ofNat 64 (n+1))
    (small : n+1 < 2^32) (take : i+(n+1) ≤ len) (room : i+(n+1) ≤ m) :
    Reaches X (EndAt X im base dst m (Copy.placed ws arr (i+(n+1))) (p+18) (i+(n+1)) a v)
      (6*(n+1)) a v := by
  induction n generalizing a v i
  all_goals
    rw [Nat.mul_succ]
    refine (pullStep read rip source si (by omega)).bind ?_
    rintro r u ⟨store,rfl,dr,move⟩
    refine (write.finish data store (j := i) (by simp [move,Table.get_set,di])
      (x := arr i) (by simp [move,Table.get_set]) (by omega)
      (by simp [move,Table.get_set,cx]) small).bind ?_
    rintro b w ⟨here,df,regs,stored,wrote⟩
    rw [placed_step] at stored
    have keep : Still a b := by
      rintro g (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [regs,move,Table.get_set]
    have ptr : b.gpr.get .rdi = addr dst (i+1) := by simp [regs,Table.get_set]
  case zero =>
    rw [Reaches]
    exact ⟨here,ptr,keep,df.trans dr,stored,wrote⟩
  case succ n ih =>
    rw [ite_eq_right (Nat.succ_ne_zero _)] at here
    have s : b.gpr.get .rsi = addr src (i+1) := by simp [regs,move,Table.get_set]
    have src' := wrote.cells source data.before apart
    rw [show i+(n+1+1) = i+1+(n+1) by omega]
    refine (ih stored src' here s ptr (by simp [regs,Table.get_set])
      (by omega) (by omega) (by omega)).mono ?_
    rintro c u ⟨endAt,ptr',more,df',mem,rest⟩
    exact ⟨endAt,ptr',keep.trans more,df'.trans (df.trans dr),mem,wrote.trans rest⟩

theorem copy (code : Slice im p copyWords)
    (data : Cells X base (text im) dst m ws v)
    (source : Cells X base (text im) src len arr v)
    (apart : src.toNat + 8*len ≤ dst.toNat ∨ dst.toNat + 8*m ≤ src.toNat)
    (rip : a.rip = pc base p)
    (si : a.gpr.get .rsi = src) (di : a.gpr.get .rdi = dst)
    (cx : a.gpr.get .rcx = BitVec.ofNat 64 n)
    (pos : 0 < n) (small : n < 2^32) (take : n ≤ len) (room : n ≤ m) :
    Reaches X (EndAt X im base dst m (Copy.placed ws arr n) (p+18) n a v)
      (6*n) a v := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨read,write⟩ := Slice.split (xs := pull) (ys := nextWord 0xee) code
    have empty : Copy.placed ws arr 0 = ws := by funext j; simp [Copy.placed]
    have run := copySuffix read (iteration (k := 7) (p := p) write (.inr ⟨rfl,rfl⟩))
      (i := 0) (ws := ws) (empty.symm ▸ data) source apart rip (by simpa [addr,disp,Bits.ofNat] using si)
      (by simpa [addr,disp,Bits.ofNat] using di) cx small (by omega) (by omega)
    simpa only [Nat.zero_add] using run

#print axioms copySuffix
#print axioms copy

end LeanExe.X86.Execution.Bulk
