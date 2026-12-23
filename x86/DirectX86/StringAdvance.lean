module

public import DirectX86.StringPlan
public import DirectX86.CallerCells

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {r : Regs} {i k : Nat} {p q : U64} {j : StringInstr}
variable {fromPtr : Option U64} {vals ws : Words}

open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V : MachineView}

theorem remaining (cx : (r.gpr.get .rcx).toNat = count) :
    (ins fromPtr).remaining s.env r = .ret (count,r) := by
  change Prog.ret ((Bits.zext 64 (r.gpr.get .rcx)).toNat,r) = _
  rw [Bits.zext,BitVec.setWidth_eq,cx]

def laterGpr (gs : Table Gpr U64) (ptr : Option U64) (q : U64) (k : Nat) : Table Gpr U64 :=
  let src := match ptr with
    | none => gs
    | some p => gs.set .rsi (addr p k)
  src.set .rdi (addr q k)

def afterGpr (gs : Table Gpr U64) (ptr : Option U64) (q : U64) (count k : Nat) : Table Gpr U64 :=
  (laterGpr gs ptr q k).set .rcx (BitVec.ofNat 64 (count-k))

def advance (r : Regs) (ptr : Option U64) (q : U64) (count k : Nat) : Regs :=
  {r with gpr := afterGpr r.gpr ptr q count k}

theorem step {g : Gpr} (df : r.flags.df = false) (reg : r.gpr.get g = p) :
    (ins fromPtr).step g k s.env r =
      .ret ((),{r with gpr := r.gpr.set g (addr p k)}) := by
  rw [StringInstr.step]
  exact bind_done (pointer (s := s) (op := operation fromPtr) (i := k) df reg) rfl

theorem pointers (regs : Registers r fromPtr q count vals) :
    (ins fromPtr).advance k s.env r =
      .ret ((),{r with gpr := laterGpr r.gpr fromPtr q k}) := by
  cases fromPtr with
  | none => exact bind_done (step (s := s) (fromPtr := none) (k := k) regs.df regs.di) rfl
  | some p =>
    refine bind_done (step (s := s) (fromPtr := some p) (k := k) regs.df (regs.si p rfl)) ?_
    refine bind_done (step (s := s) (fromPtr := some p) (k := k)
      (r := {r with gpr := r.gpr.set .rsi (addr p k)}) (g := .rdi) (p := q) regs.df ?_) rfl
    simp [Table.get_set,regs.di]

def shiftPtr (ptr : Option U64) (k : Nat) := ptr.map (addr · k)

theorem Setup.shift {a b : IntRegs} (start : Setup a fromPtr q count vals)
    (eq : b.gpr = afterGpr a.gpr fromPtr q count i) (same : b.flags = a.flags) :
    Setup b (shiftPtr fromPtr i) (addr q i) (count-i) (fromSlot vals i) := by
  have bound : count < 2^64 := start.cx ▸ (a.gpr.get .rcx).isLt
  refine ⟨by rw [same,start.df],?_,?_,?_,?_⟩
  · simp only [eq,afterGpr,Table.get_set_self,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · simp [eq,afterGpr,laterGpr,Table.get_set]
  · intro p ptr
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ptr
    subst fromPtr
    simp [eq,afterGpr,laterGpr,Table.get_set]
  · intro ptr
    have none : fromPtr = Option.none := by simpa [shiftPtr] using ptr
    rw [start.ax none,eq,none]
    funext j
    simp [fromSlot,afterGpr,laterGpr,Table.get_set]

theorem Registers.advance (regs : Registers r fromPtr q count vals) (k : Nat) :
    Registers (advance r fromPtr q count k) (shiftPtr fromPtr k) (addr q k)
      (count-k) (fromSlot vals k) :=
  Setup.shift (a := intRegs r.user) (b := intRegs (String.advance r fromPtr q count k).user)
    (i := k) regs rfl rfl

theorem advance_ordinary {config : UserConfig} (o : Ordinary config r) :
    Ordinary config (advance r fromPtr q count k) :=
  ⟨{o.user with},o.system,o.hidden⟩

theorem addr_addr : addr (addr p i) k = addr p (i+k) := by
  unfold addr disp Bits.ofNat
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem afterGpr_twice {gs : Table Gpr U64} :
    afterGpr (afterGpr gs fromPtr q count i) (shiftPtr fromPtr i) (addr q i) (count-i) k =
      afterGpr gs fromPtr q count (i+k) := by
  refine Table.ext _ _ fun g => ?_
  cases fromPtr <;> simp [afterGpr,shiftPtr,laterGpr,Table.get_set,addr_addr,Nat.sub_sub]
  all_goals by_cases c : g = .rcx <;> by_cases d : g = .rdi <;>
    by_cases a : g = .rsi <;> simp [c,d,a]

theorem advance_twice :
    advance (advance r fromPtr q count i) (shiftPtr fromPtr i) (addr q i) (count-i) k =
      advance r fromPtr q count (i+k) := by
  simp only [advance,afterGpr_twice]

theorem cell_bytes (c : Cells X base code q count ws V) {la : Nat}
    (a : q.toNat ≤ la) (b : la < q.toNat + 8*count) :
    (V.kernel.space.lookup .write la).isSome := by
  let j := (la - q.toNat) / 8
  have lt : j < count := by unfold j; omega
  have start := c.address lt
  let d := la - (addr q j).toNat
  have small : d < 8 := by unfold d; unfold j at *; omega
  obtain ⟨b,h,_⟩ := (c.data j lt .write (.inr rfl)).at (k := d) small
  rw [show (addr q j).toNat + d = la by unfold d; unfold j at *; omega] at h
  exact Option.isSome_of_eq_some h

theorem window {u : Regs} (maps : Mapped s X V) (c : Cells X base code q count ws V)
    (cx : (s.env.start.gpr.get .rcx).toNat = count) (left : (u.gpr.get .rcx).toNat = count - i) :
    Window s u (addr q i) := by
  refine ⟨maps.space.symm ▸ c.apart, ?_⟩
  rw [cx,left]
  intro j lt la hit
  have bound : i+j < count := by omega
  rw [show count - (count - i - j) = i+j by omega, addr_addr] at hit
  have p := window_inside bound c.room (c.address bound) hit
  rw [maps.space]
  exact ⟨Nat.lt_trans p.2 c.room,cell_bytes c p.1 p.2⟩

#print axioms window

#print axioms pointers
#print axioms Registers.advance
#print axioms advance_twice

end LeanExe.X86.Memory.String
