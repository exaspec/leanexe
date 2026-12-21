module

public import DirectX86.SseRadical

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

theorem magnitude32 (m : Nat) :
    rootMagnitude false m = Wasm.IEEE32.roundSqrtMagnitude m := by
  unfold rootMagnitude Wasm.IEEE32.roundSqrtMagnitude shift
  rw [show scale false = 149 by rfl,show precision false = 23 by rfl]
  erw [show integerRaw false false = Wasm.IEEE32.roundScaledMagnitude false by rfl]
  rfl

theorem rawRoot32 (x : UInt32) :
    sqrtRaw false x = Wasm.f32Sqrt x := by
  simp only [sqrtRaw,magnitude32]
  rfl

theorem radical32 (x : UInt32) :
    canonical false (radical false Mxcsr.initial x.toBitVec x.toBitVec).value =
      (Wasm.f32Sqrt x).toUInt64.toBitVec :=
  (repr_root false x).trans (congrArg (repr false) (rawRoot32 x))

#print axioms radical32

set_option exponentiation.threshold 1074

theorem magnitude64 (m : Nat) :
    rootMagnitude true m = Wasm.IEEE64.roundSqrtMagnitude m := by
  unfold rootMagnitude Wasm.IEEE64.roundSqrtMagnitude shift
  rw [show scale true = 1074 by rfl,show precision true = 52 by rfl]
  erw [show integerRaw true false = Wasm.IEEE64.roundScaledMagnitude false by rfl]
  rfl

theorem rawRoot64 (x : UInt64) :
    sqrtRaw true x = Wasm.f64Sqrt x := by
  simp only [sqrtRaw,magnitude64]
  rfl

theorem radical64 (x : UInt64) :
    canonical true (radical true Mxcsr.initial x.toBitVec x.toBitVec).value =
      (Wasm.f64Sqrt x).toBitVec :=
  (repr_root true x).trans (congrArg (repr true) (rawRoot64 x))

#print axioms radical64

end LeanExe.X86.Execution.SSE
