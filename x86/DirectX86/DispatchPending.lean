module

public import DirectX86.DispatchWindow

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {idx : Nat} {fd : UInt32} {mem : Wasm.Mem}

def buffer (ptr : UInt32) : U64 := widen ptr + layout.heap

structure Pending (s : Site) (start : IntRegs) (idx : Nat) (fd ptr len : UInt32)
    (a : IntRegs) : Prop extends Saved start a where
  args : a.gpr.get .r8 = s.vector
  index : a.gpr.get .r9 = Bits.ofNat 64 idx
  di : a.gpr.get .rdi = widen fd
  si : a.gpr.get .rsi = buffer ptr
  dx : a.gpr.get .rdx = widen len

theorem widen_addr (p : UInt32) : (widen p).toNat = p.toNat := by
  simp [widen, Bits.toNat]

theorem advance_addr (p : UInt32) {q : U64} (low : q.toNat < 2^47) :
    (widen p + q).toNat = q.toNat + p.toNat := by
  have x := widen_addr p
  have y := p.toNat_lt
  unfold Bits.toNat at x low ⊢
  rw [BitVec.toNat_add, x]
  omega

theorem buffer_addr (ptr : UInt32) : (buffer ptr).toNat = layout.heap.toNat + ptr.toNat :=
  advance_addr ptr (q := layout.heap) (by decide)

theorem readyIO {ptr len : UInt32} (code : HostCode X v) (rip : a.rip = pc base 0xa6)
    (input : TransferRegs s start idx fd ptr len a) :
    Path X (fun b w => w = v ∧ b.rip = pc base 0xad ∧ Pending s start idx fd ptr len b) a v := by
  refine code.set (n := 7) rip (GPR.aluImmDF .add .rsi 0x41a5e0) (by decide +kernel) ?_
  intro f df
  refine .done ⟨rfl, rfl, input.toSaved.trans
    (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans input.direction)),
    input.args, input.index, input.di, ?_, input.dx⟩
  change a.gpr.get .rsi + 0x41a5e0#64 = _
  rw [input.si]
  rfl

#print axioms readyIO

end LeanExe.X86.StaticSum
