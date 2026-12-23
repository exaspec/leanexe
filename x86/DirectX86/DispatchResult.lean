module

public import DirectX86.DispatchPending
public import DirectX86.StoreOps

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

def countAddr : Nat := layout.heap.toNat + 8

def putCount (v : MachineView) (n : UInt32) := putBytes v countAddr (bytes32 n)

def resultView (s : Site) (v : MachineView) (n error : UInt32) :=
  putBytes (putCount v n) s.vector.toNat (widen error).toBytes

structure Destination (X : Setting) (s : Site) (v : MachineView) : Prop where
  length : ∃ old, mapped X v countAddr (bytes32 old)
  aligned : s.vector.toNat % 8 = 0
  low : s.vector.toNat < 2^47
  separate : s.vector.toNat + 8 ≤ countAddr ∨ countAddr + 4 ≤ s.vector.toNat
  slot : ∃ w, word X v s.vector.toNat w
  apart : v.kernel.space.Apart

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {n error : UInt32}

theorem Destination.slotAfter (dst : Destination X s v) (n : UInt32) :
    ∃ w, word X (putCount v n) s.vector.toNat w := by
  obtain ⟨w, slot⟩ := dst.slot
  exact ⟨w, mapped.keep (ys := bytes32 n) slot dst.apart dst.separate⟩

private theorem writeResult (code : HostCode X (putCount v n))
    (rip : a.rip = pc base 0xdd) (same : Saved start a)
    (args : a.gpr.get .r8 = s.vector) (dx : a.gpr.get .rdx = widen error)
    (dst : Destination X s v) (ret : Resume X s start (resultView s v n error)) :
    Path X (Resumed s start 0 (resultView s v n error)) a (putCount v n) := by
  obtain ⟨w, held⟩ := dst.slotAfter n
  refine code.set (n := 2) rip (GPR.xor32 .rax) (by decide +kernel) ?_
  intro f df
  refine code.step (off := 0xdf) (n := 3) rfl (fun _ _ _ plain rs =>
    Bounds.storeAt_run (base := .r8) (src := .rdx) (d := 0) (p := s.vector) (value := w)
      plain rs ((BitVec.add_zero _).trans args) dst.aligned dst.low (held .write (.inr rfl)) ?_)
    (by decide +kernel)
  change Loop.Path X _ _ (putBytes (putCount v n) s.vector.toNat (a.gpr.get .rdx).toBytes)
  rw [dx]
  exact ret.run (off := 0xe2) rfl (by decide +kernel)
    (same.trans (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans same.direction))) rfl

theorem completeIO (code : HostCode X v) (rip : a.rip = pc base 0xd7)
    (same : Saved start a) (args : a.gpr.get .r8 = s.vector)
    (ax : GPR.low a.gpr .rax = n.toBitVec) (dx : a.gpr.get .rdx = widen error)
    (dst : Destination X s v) (ret : Resume X s start (resultView s v n error)) :
    Path X (Resumed s start 0 (resultView s v n error)) a v := by
  obtain ⟨old, len⟩ := dst.length
  have addr : Memory.atBase {a with rip := pc base 0xdd} none + 0x1950b = 0x41a5e8 :=
    show pc base 0xdd + 0x1950b = 0x41a5e8 by decide +kernel
  have saved : HostCode X (putCount v n) :=
    ⟨code.held.store_outside (start := countAddr) (more := bytes32 n)
      dst.apart (.inl (by decide +kernel)), code.low⟩
  refine code.step (n := 6) rip (fun _ _ _ plain rs =>
    Memory.write32 (base := none) (d := 0x1950b) (src := .rax) (p := 0x41a5e8)
      plain rs addr (by decide) (by decide) (len .write (.inr rfl)) rfl ?_) (by decide +kernel)
  change Loop.Path X _ _ (putBytes v countAddr (GPR.low a.gpr .rax).toBytes)
  rw [ax]
  exact writeResult saved rfl (same.trans
    (.of_eq rfl rfl rfl rfl rfl rfl rfl same.direction)) args dx dst ret

#print axioms completeIO

end LeanExe.X86.StaticSum
