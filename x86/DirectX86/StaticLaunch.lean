module

public import DirectX86.ElfHost

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Link

theorem Launch.of_started {e : Disk} {im : Native.Image} {n : Nat} {X : Setting}
    {s : UserMachine Linux.interface Linux.State} {u : UserRegs}
    (disk : Layout e im) (h : Started e n X s u)
    (room : stackUse + 24 ≤ n) (policy : Budget.restartSafe X.config)
    (cpu : X.config.Supports processorFeatures) :
    Launch e X (initialSp u-16) (initialMachine s u) := by
  have gap := h.above layout.heap.toNat (heapSize-1) disk.bss
  have : 0 < heapSize := by decide
  have low := h.low
  have align := h.aligned
  have sp : initialSp u-16+16 = initialSp u := by omega
  refine ⟨h.memory,⟨by omega,by omega,by omega⟩,?_,policy,cpu,h.entry.rip,?_,?_,?_⟩
  · intro a lower _ upper
    change initialSp u-16-stackUse-8 ≤ a at lower
    exact h.slot a (by omega) (by omega)
  · rw [sp]
    change u.gpr.get .rsp = Bits.ofNat 64 (u.gpr.get .rsp).toNat
    simp [Bits.ofNat,Bits.toNat]
  · change u.flags.df = false
    rw [h.entry.flags]
    rfl
  · change SIMD.standard (simd u)
    simp only [SIMD.standard,simd,h.entry.floats.2]

#print axioms Launch.of_started

end LeanExe.X86.StaticSum
