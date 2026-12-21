module

public import DirectX86.StaticExit
public import DirectX86.NearCall
public import DirectX86.MappedStore

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

def stackUse : Nat := 12560

structure Stack (top : Nat) : Prop where
  after : layout.heap.toNat + heapSize + stackUse + 8 ≤ top
  low : top + 16 < 2^47
  aligned : top % 16 = 0

variable {top : Nat} {X : Setting} {v : MachineView}

theorem Stack.room (s : Stack top) : 0x10040a5e0 + stackUse + 8 ≤ top := s.after

theorem Stack.alignedLow (s : Stack top) : (top-stackUse-8) % 8 = 0 := by
  have := s.aligned
  unfold stackUse
  omega

theorem Stack.pointer (s : Stack top) :
    (Bits.ofNat 64 (top+8)).toNat = top+8 ∧ (Bits.ofNat 64 (top-8)).toNat = top-8 := by
  have := s.low
  simp only [Bits.toNat, Bits.ofNat, BitVec.toNat_ofNat]
  omega

theorem Stack.align (s : Stack top) :
    Bits.ofNat 64 (top+8) &&& (-16#64) = Bits.ofNat 64 top := by
  let p := Bits.ofNat 64 (top+8)
  have low : p &&& 15#64 = 8#64 := by
    apply BitVec.eq_of_toNat_eq
    have same : BitVec.toNat p = top+8 := s.pointer.1
    rw [BitVec.toNat_and, same, show (15#64).toNat = 2^4-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    change (top+8) % 16 = 8
    have := s.aligned
    omega
  have eq : (p &&& -16#64) + 8#64 = p := by
    rw [← low, BitVec.add_eq_or_of_and_eq_zero, ← BitVec.and_or_distrib_left]
    · exact BitVec.and_allOnes
    · rw [BitVec.and_assoc, BitVec.and_comm (-16#64), BitVec.and_assoc,
        show 15#64 &&& -16#64 = 0 from rfl]
      simp
  have init : p = Bits.ofNat 64 top + 8#64 := BitVec.ofNat_add ..
  have cancel := congrArg (· - 8#64) (eq.trans init)
  simpa only [BitVec.add_sub_cancel] using cancel

def site (top : Nat) : Site :=
  ⟨layout, guest, top-stackUse-8, top, 0, 0, pc base 0x116, Bits.ofNat 64 budget⟩

theorem Stack.stackBytes (s : Stack top) : (site top).stackBytes = stackUse := by
  have := s.room
  simp only [Site.stackBytes, site]
  omega

def pushed (v : MachineView) (top : Nat) (rbp : U64) :=
  putBytes v (top+8) rbp.toBytes

def dataAddr : Nat := layout.heap.toNat + 4096

def filled (v : MachineView) := putBytes v dataAddr [0x30, 0x0a]

def called (v : MachineView) (top : Nat) :=
  putBytes v (top-8) (pc base 0x116).toBytes

def startPC : U64 := pc guest startOffset

structure Jumped (top : Nat) (a : IntRegs) : Prop where
  rip : a.rip = startPC
  rsp : a.gpr.get .rsp = Bits.ofNat 64 (top-8)
  inst : a.gpr.get .rdi = layout.base
  vector : a.gpr.get .rsi = 0
  df : a.flags.df = false

def AfterCall (top : Nat) (v : MachineView) (a : IntRegs) (w : MachineView) : Prop :=
  w = called (filled v) top ∧ Jumped top a

theorem callGuest {a : IntRegs} {old : U64}
    (s : Stack top) (code : HostCode X v) (rip : a.rip = pc base 0x114)
    (rsp : a.gpr.get .rsp = Bits.ofNat 64 top)
    (inst : a.gpr.get .rdi = layout.base) (vector : a.gpr.get .rsi = 0)
    (target : a.gpr.get .rax = startPC) (df : a.flags.df = false)
    (slot : word X v (top-8) old) :
    Path X (fun b w => w = called v top ∧ Jumped top b) a v := by
  have room := s.room
  have al := s.aligned
  have low := s.low
  let q := Bits.ofNat 64 (top-8)
  have arg : a.gpr.get .rsp = q + 8#64 := by
    dsimp only [q, Bits.ofNat]
    rw [rsp, Bits.ofNat, show 8#64 = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, show top-8+8 = top by omega]
  have writable : PointsTo v.kernel.space X.footprint v.mem .write q.toNat old.toBytes := by
    rw [show q.toNat = top-8 from s.pointer.2]
    exact slot .write (.inr rfl)
  have pos : q.toNat = top-8 := s.pointer.2
  have valid : (a.gpr.get .rax).toNat < 2^47 := by rw [target]; decide
  refine code.step (n := 2) rip (fun _ _ _ plain rs =>
    Runtime.viaRegister (g := .rax) plain rs (by omega) (by omega) arg writable rfl valid ?_)
    (by decide +kernel)
  refine .done ⟨?_, target, rfl, inst, vector, df⟩
  unfold called putBytes
  rw [← pos]

#print axioms callGuest

end LeanExe.X86.StaticSum
