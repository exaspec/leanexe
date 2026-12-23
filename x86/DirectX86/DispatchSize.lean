module

public import DirectX86.IovArgs
public import DirectX86.HeapBytes
public import DirectX86.GuardOps

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

def widen (x : UInt32) : U64 := x.toBitVec.setWidth 64

structure TransferRegs (s : Site) (start : IntRegs) (idx : Nat) (fd ptr len : UInt32)
    (a : IntRegs) : Prop extends Saved start a where
  args : a.gpr.get .r8 = s.vector
  index : a.gpr.get .r9 = Bits.ofNat 64 idx
  di : a.gpr.get .rdi = widen fd
  si : a.gpr.get .rsi = widen ptr
  dx : a.gpr.get .rdx = widen len

abbrev inMemory (mem : Wasm.Mem) :=
  16 ≤ mem.pages * 65536 ∧
  (mem.read32 0).toNat + (mem.read32 4).toNat ≤ mem.pages * 65536 ∧
  (mem.read32 0).toNat + (mem.read32 4).toNat ≤ 2^32

def roomFor (mem : Wasm.Mem) := (mem.read32 0).toNat + (mem.read32 4).toNat ≤ mem.pages * 65536

theorem inMemory_iff {mem : Wasm.Mem} (limit : mem.pages ≤ 65535) :
    inMemory mem ↔ mem.pages ≠ 0 ∧ roomFor mem := by
  unfold inMemory roomFor
  omega

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {idx : Nat} {fd ptr len : UInt32} {mem : Wasm.Mem}

private theorem short (pages : Nat) (limit : pages ≤ 65535)
    (len ptr : UInt32) (f : Flags) :
    Cond.below.holds (compareFlags (Bits.ofNat 64 pages <<< 16) (widen len + widen ptr) f)
      = true ↔ pages * 65536 < ptr.toNat + len.toNat := by
  rw [Cond.holds, Budget.carry]
  have := len.toNat_lt
  have := ptr.toNat_lt
  simp only [widen, Bits.ofNat, Bits.toNat, BitVec.toNat_shiftLeft, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt32.toNat_toBitVec, Nat.shiftLeft_eq]
  omega

theorem checkSize (code : HostCode X v) (input : IOArgs s start idx fd a)
    (rip : a.rip = pc base 0x73) (ax : a.gpr.get .rax = Bits.ofNat 64 mem.pages)
    (limit : mem.pages ≤ 65535)
    (heap : Heap X v layout.heap.toNat heapSize mem) :
    Path X (fun b w => w = v ∧ TransferRegs s start idx fd (mem.read32 0) (mem.read32 4) b ∧
      b.rip = pc base (if mem.pages * 65536 < (mem.read32 0).toNat + (mem.read32 4).toNat
        then 0xe9 else 0x8e)) a v := by
  have addrLen : pc base (0x73+6) + 0x1956b = 0x41a5e4 := by decide +kernel
  have addrPtr : pc base (0x79+6) + 0x19561 = 0x41a5e0 := by decide +kernel
  have read4 := heap.read32 (p := 4) (by decide) .read (.inl rfl)
  have read0 := heap.read32 (p := 0) (by decide) .read (.inl rfl)
  refine code.step (n := 6) rip (fun _ _ _ plain rs =>
    Memory.read32 (base := none) (d := 0x1956b) (dst := .rcx) (p := 0x41a5e4)
      (v := (mem.read32 4).toBitVec) plain rs addrLen (by decide) (by decide) read4 ?_)
    (by decide +kernel)
  refine code.step (off := 0x79) (n := 6) rfl (fun _ _ _ plain rs =>
    Memory.read32 (base := none) (d := 0x19561) (dst := .rsi) (p := 0x41a5e0)
      (v := (mem.read32 0).toBitVec) plain rs addrPtr (by decide) (by decide) read0 ?_)
    (by decide +kernel)
  refine code.set (off := 0x7f) (n := 4) rfl (GPR.shift16 .rax) (by decide +kernel) ?_
  intro f df
  refine code.step (off := 0x83) (n := 3) rfl (fun _ _ _ _ _ =>
    Computes.movReg (g := .rdx) (src := .rcx) ?_) (by decide +kernel)
  refine code.set (off := 0x86) (n := 3) rfl (GPR.add64 .rcx .rsi) (by decide +kernel) ?_
  intro g dg
  refine code.step (off := 0x89) (n := 3) rfl (fun _ _ _ _ _ => Loop.compare ?_) (by decide +kernel)
  refine choose (ip := 0x8c) (n := 2) code rfl .below 0xe9
    (mem.pages * 65536 < (mem.read32 0).toNat + (mem.read32 4).toNat)
    (by decide +kernel) (by decide) ?_ ?_
  · change Cond.below.holds (compareFlags (a.gpr.get .rax <<< 16)
      (widen (mem.read32 4) + widen (mem.read32 0)) g) = true ↔ _
    rw [ax]
    exact short _ limit _ _ _
  · exact .done ⟨rfl, ⟨input.toSaved.trans
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (dg.trans (df.trans input.direction))),
      input.args, input.index, input.di, rfl, rfl⟩, rfl⟩

theorem checkPages (code : HostCode X v) (input : IOArgs s start idx fd a)
    (rip : a.rip = pc base 0x6a) (fixed : s.instancePtr = layout)
    (limit : mem.pages ≤ 65535)
    (field : word X v (layout.base.toNat+8) (Bits.ofNat 64 mem.pages)) :
    Path X (fun b w => w = v ∧ IOArgs s start idx fd b ∧
      b.gpr.get .rax = Bits.ofNat 64 mem.pages ∧
      b.rip = pc base (if mem.pages = 0 then 0xe9 else 0x73)) a v := by
  have loc : Memory.atBase {a with rip := pc base 0x6e} (some .rcx) + 8 = 0x41a548 := by
    change a.gpr.get .rcx + 8#64 = _
    rw [input.inst, fixed]
    rfl
  refine code.step (n := 4) rip (fun _ _ _ plain rs =>
    Memory.read64 (base := some .rcx) (d := 8) (dst := .rax) (p := 0x41a548)
      (v := Bits.ofNat 64 mem.pages) plain rs loc (by decide) (by decide) (field .read (.inl rfl)) ?_)
    (by decide +kernel)
  refine code.step (off := 0x6e) (n := 3) rfl (fun _ _ _ _ _ =>
    testDF (g := .rax) ?_) (by decide +kernel)
  intro f z df
  refine choose (ip := 0x71) (n := 2) code rfl .equal 0xe9 (mem.pages = 0)
    (by decide +kernel) (by decide) ?_ ?_
  · change f.zf = (Bits.ofNat 64 mem.pages == 0#64) at z
    change f.zf = true ↔ _
    rw [z, beq_iff_eq, ← BitVec.toNat_inj]
    simp only [Bits.ofNat, BitVec.toNat_ofNat]
    omega
  · exact .done ⟨rfl, input.after
      (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans input.direction)) rfl rfl rfl rfl, rfl, rfl⟩

#print axioms checkPages
#print axioms checkSize

end LeanExe.X86.StaticSum
