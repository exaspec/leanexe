module

public import DirectX86.StaticStack

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

structure BootMemory (X : Setting) (top : Nat) (v : MachineView) : Prop where
  apart : v.kernel.space.Apart
  code : HostCode X v
  pointer : PointsTo v.kernel.space X.footprint v.mem .read startWord
    (Bits.ofNat 64 startOffset).toBytes
  literal : mapped X v dataAddr [0, 0]
  save : ∃ old, word X v (top-8) old

variable {X : Setting} {top : Nat} {v : MachineView} {a : IntRegs}

theorem BootMemory.push (m : BootMemory X top v) (s : Stack top) (rbp : U64) :
    BootMemory X top (pushed v top rbp) := by
  have after := s.room
  obtain ⟨old, save⟩ := m.save
  refine ⟨m.apart, ⟨m.code.held.store_outside m.apart (.inl ?_), m.code.low⟩,
    m.pointer.store_outside m.apart (.inl ?_), mapped.keep m.literal m.apart (.inl ?_),
    old, mapped.keep save m.apart (.inl ?_)⟩
  · change 0x401000 + 311 ≤ top+8
    omega
  · change 0x4193e0 + 8 ≤ top+8
    omega
  · change 0x41b5e0 + 2 ≤ top+8
    omega
  · change top-8+8 ≤ top+8
    omega

private theorem writeData (s : Stack top) (m : BootMemory X top v)
    (rip : a.rip = pc base 0x10b) (rsp : a.gpr.get .rsp = Bits.ofNat 64 top)
    (inst : a.gpr.get .rdi = layout.base) (vector : a.gpr.get .rsi = 0)
    (target : a.gpr.get .rax = startPC) (df : a.flags.df = false) :
    Path X (AfterCall top v) a v := by
  have after := s.room
  obtain ⟨old, save⟩ := m.save
  have slot : word X (filled v) (top-8) old := by
    refine mapped.keep save m.apart (.inr ?_)
    change 0x41b5e0 + 2 ≤ top-8
    omega
  have code : HostCode X (filled v) :=
    ⟨m.code.held.store_outside m.apart (.inl (by decide)), m.code.low⟩
  have destination : Memory.atBase {a with rip := pc base (0x10b + 9)} none + 0x1a4cc = 0x41b5e0 := by
    change pc base (0x10b + 9) + 0x1a4cc = 0x41b5e0
    decide +kernel
  refine m.code.step (n := 9) rip (fun _ _ _ plain rs =>
    Memory.write16Imm (a := {a with rip := pc base (0x10b + 9)}) (base := none) (d := 0x1a4cc) (p := 0x41b5e0) (v := 0xa30)
      plain rs destination (by decide) (by decide) (m.literal .write (.inr rfl)) rfl ?_) (by decide +kernel)
  exact callGuest s code rfl rsp inst vector target df slot

private theorem loadTarget (s : Stack top) (m : BootMemory X top v)
    (rip : a.rip = pc base 0xf0) (sp : a.gpr.get .rsp = Bits.ofNat 64 (top+8))
    (df : a.flags.df = false) : Path X (AfterCall top v) a v := by
  have source : pc base (0xf0 + 7) + 0x182e9 = 0x4193e0 := by decide +kernel
  refine m.code.step (n := 7) rip (fun _ _ _ plain rs =>
    Memory.read64 (base := none) (d := 0x182e9) (dst := .rax) (p := 0x4193e0)
      plain rs source (by decide) (by decide) m.pointer ?_) (by decide +kernel)
  refine m.code.set (off := 0xf7) (n := 2) rfl (GPR.xor32 .rsi) (by decide +kernel) ?_
  intro _ df₁
  refine m.code.step (off := 0xf9) (n := 5) rfl (fun _ _ _ _ _ =>
    setImm (g := .rdi) (n := 0x41a540) ?_) (by decide +kernel)
  refine m.code.set (off := 0xfe) (n := 6) rfl (GPR.aluImmDF .add .rax 0x401140)
    (by decide +kernel) ?_
  intro _ df₂
  refine m.code.step (off := 0x104) (n := 3) rfl (fun _ _ _ _ _ =>
    Computes.movReg (g := .rbp) (src := .rsp) ?_) (by decide +kernel)
  refine m.code.set (off := 0x107) (n := 4) rfl (GPR.aluImmDF .and .rsp (-16))
    (by decide +kernel) ?_
  intro _ df₃
  have target : AluOp.add.apply (Bits.ofNat 64 startOffset) 0x401140 = startPC := by decide +kernel
  refine writeData s m rfl ?_ rfl rfl target (df₃.trans (df₂.trans (df₁.trans df)))
  change a.gpr.get .rsp &&& -16#64 = _
  rw [sp, s.align]

theorem boot {old : U64} (s : Stack top) (m : BootMemory X top v)
    (rip : a.rip = Bits.ofNat 64 entry) (sp : a.gpr.get .rsp = Bits.ofNat 64 (top+16))
    (df : a.flags.df = false) (slot : word X v (top+8) old) :
    Path X (AfterCall top (pushed v top (a.gpr.get .rbp))) a v := by
  let p := Bits.ofNat 64 (top+8)
  have atPtr : p.toNat = top+8 := s.pointer.1
  have al := s.aligned
  have low := s.low
  have rsp : a.gpr.get .rsp = p + 8#64 := by
    rw [sp, show top+16 = top+8+8 from rfl]
    exact BitVec.ofNat_add ..
  have save : PointsTo v.kernel.space X.footprint v.mem .write p.toNat old.toBytes := by
    rw [atPtr]
    exact slot .write (.inr rfl)
  refine m.code.step (off := 0xef) (n := 1) rip (fun _ _ _ plain rs =>
    Computes.push (g := .rbp) plain rs (by omega) (by omega) rsp save rfl ?_) (by decide +kernel)
  rw [atPtr]
  exact loadTarget s (m.push s _) rfl rfl df

#print axioms boot

end LeanExe.X86.StaticSum
