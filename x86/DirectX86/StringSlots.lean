module

public import DirectX86.StringChain
public import DirectX86.CopiedWords
public import DirectX86.QuietAfter

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot _root_.X86.Demo Dispatch Execution Native Native.Interval Execution.Sim
variable {X : Setting} {V W : MachineView} {z : Machine} {code : List Byte}
    {i n k count base off : Nat} {p q src dst : U64} {fromPtr : Option U64}
    {vals ws arr : Words} {im : Native.Image}

theorem preserved {a b : IntRegs} (eq : b.gpr = afterGpr a.gpr fromPtr q count i) :
    Still a b := by
  rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    cases fromPtr <;> simp [eq,afterGpr,laterGpr,Table.get_set]

theorem prefixCells (cells : Cells X base code p n ws V) (le : count ≤ n) :
    Cells X base code p count ws V :=
  ⟨cells.apart,cells.before,cells.aligned,by have := cells.room; omega,cells.text,
    fun i lt => cells.data i (Nat.lt_of_lt_of_le lt le)⟩

theorem prefixWritten (dest : Cells X base code q n ws V) (pos : 0 < count) (le : count ≤ n)
    (out : Outside X q count V W)
    (written : Cells X base code q count (Copy.placed ws vals count) W) :
    Cells X base code q n (Copy.placed ws vals count) W ∧ Outside X q n V W := by
  refine replaceRange (us := Copy.placed ws vals count) dest (i := 0) (n := count)
    (by omega) (by omega) ?_ ?_ ?_
  · have zero : fromSlot (Copy.placed ws vals count) 0 = Copy.placed ws vals count := by
      funext j; simp [fromSlot]
    rw [addr_zero,zero]
    exact written
  · rwa [addr_zero]
  · intro j hj sep
    rw [Copy.placed,ite_eq_right (by omega)]

theorem copyWords
    (bytes : Slice im off [0xf3,0x48,0xa5])
    (dest : Cells X base (text im) dst n ws z.v)
    (source : Cells X base (text im) src k arr z.v)
    (apart : dst.toNat+8*n ≤ src.toNat ∨ src.toNat+8*k ≤ dst.toNat)
    (rip : z.a.rip = pc base off) (df : z.a.flags.df = false)
    (si : z.a.gpr.get .rsi = src) (di : z.a.gpr.get .rdi = dst)
    (cx : z.a.gpr.get .rcx = BitVec.ofNat 64 count)
    (pos : 0 < count) (small : count < 2^32) (read : count ≤ k) (room : count ≤ n) :
    Quiet X z fun t => t.a.rip = pc base (off+3) ∧ t.a.gpr.get .rdi = Slot.addr dst count ∧
      Still z.a t.a ∧ t.a.flags.df = z.a.flags.df ∧ t.f = z.f ∧
      Cells X base (text im) dst n (Copy.placed ws arr count) t.v ∧ Outside X dst n z.v t.v := by
  have enc : Encoded (text im) off 3 (.string copy) := by
    rw [Encoded,text_size]
    refine ⟨bytes.bound,?_⟩
    rw [text,← List.map_drop,← List.map_take, show (im.code.data.toList.drop off).take 3 = _ from bytes.eq]
    decide +kernel
  have range : Area X base (text im) (some src) dst count arr ws z.v := by
    refine ⟨prefixCells dest room,?_⟩
    rintro p eq
    cases eq
    exact ⟨prefixCells source read,by omega⟩
  have setup : Setup z.a (some src) dst count arr := by
    refine ⟨df,?_,di,by rintro _ eq; cases eq; exact si,nofun⟩
    rw [cx]
    exact Nat.mod_eq_of_lt (by omega)
  intro β host
  refine (chain (host := host) enc rip range setup pos).mono ?_
  rintro t ⟨atNext,regs,flags,f,out,written⟩
  exact ⟨atNext,by simp [regs,afterGpr,laterGpr,Table.get_set],preserved regs,
    congrArg Flags.df flags,f,prefixWritten dest pos room out written.dest⟩

theorem zeroWords
    (bytes : Slice im off [0xf3,0x48,0xab])
    (dest : Cells X base (text im) dst n ws z.v)
    (rip : z.a.rip = pc base off) (df : z.a.flags.df = false)
    (di : z.a.gpr.get .rdi = Slot.addr dst i) (ax : z.a.gpr.get .rax = 0)
    (cx : z.a.gpr.get .rcx = BitVec.ofNat 64 count)
    (pos : 0 < count) (small : count < 2^32) (room : i+count ≤ n) :
    Quiet X z fun t => t.a.rip = pc base (off+3) ∧ Still z.a t.a ∧
      t.a.flags.df = z.a.flags.df ∧ t.f = z.f ∧
      Cells X base (text im) dst n (zeroed ws i count) t.v ∧ Outside X dst n z.v t.v := by
  have enc : Encoded (text im) off 3 (.string fill) := by
    rw [Encoded,text_size]
    refine ⟨bytes.bound,?_⟩
    rw [text,← List.map_drop,← List.map_take, show (im.code.data.toList.drop off).take 3 = _ from bytes.eq]
    decide +kernel
  have range : Area X base (text im) none (Slot.addr dst i) count (fun _ => 0) (fromSlot ws i) z.v :=
    ⟨dest.vector pos room,fun _ => nofun⟩
  have setup : Setup z.a none (Slot.addr dst i) count (fun _ => 0) := by
    refine ⟨df,?_,di,fun _ => nofun,fun _ => ?_⟩
    · rw [cx]; exact Nat.mod_eq_of_lt (by omega)
    · rw [ax]; rfl
  intro β host
  refine (chain (host := host) enc rip range setup pos).mono ?_
  rintro t ⟨atNext,regs,flags,f,out,written⟩
  refine ⟨atNext,preserved regs,congrArg Flags.df flags,f,
    replaceRange dest (by omega) room ?_ out ?_⟩
  · have eq : fromSlot (zeroed ws i count) i = Copy.placed (fromSlot ws i) (fun _ => 0) count := by
      funext j; simp [fromSlot,zeroed,Copy.placed]
    rw [eq]
    exact written.dest
  · intro j hj sep
    rw [zeroed,ite_eq_right (by omega)]

#print axioms copyWords
#print axioms zeroWords

end LeanExe.X86.Memory.String
