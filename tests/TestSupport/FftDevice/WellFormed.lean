module

public import TestSupport.FftDevice.Kernels
public import LeanExe.WGSL.RoundTrip
public import LeanExe.PTX.RoundTrip

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Device

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem web_ready : webTranspose.wfb = true := by decide +kernel

namespace PTXProof

open LeanExe.PTX

private instance (x : Src32) : Decidable x.WF := by cases x <;> rw [Src32.WF] <;> infer_instance
private instance (x : Src64) : Decidable x.WF := by cases x <;> rw [Src64.WF] <;> infer_instance
private instance (x : SrcF) : Decidable x.WF := by cases x <;> rw [SrcF.WF] <;> infer_instance
private instance (x : Instr) : Decidable x.WF := by cases x <;> rw [Instr.WF] <;> infer_instance

mutual
  private def checkStmt (x : Stmt) : Decidable x.WF := by
    cases x with
    | instr g i => cases g <;> rw [Stmt.WF] <;> infer_instance
    | ite p t e =>
      letI := checkBody t
      letI := checkBody e
      rw [Stmt.WF]
      infer_instance
    | while_ c p b =>
      letI := checkBody c
      letI := checkBody b
      rw [Stmt.WF]
      infer_instance
    | ret => rw [Stmt.WF]; infer_instance
  private def checkBody (xs : List Stmt) : Decidable (Stmt.ListWF xs) := by
    cases xs with
    | nil => rw [Stmt.ListWF]; infer_instance
    | cons x rest =>
      letI := checkStmt x
      letI := checkBody rest
      rw [Stmt.ListWF]
      infer_instance
end

private instance (m : LeanExe.PTX.Module) : Decidable m.WF := by
  letI := checkBody m.body
  unfold LeanExe.PTX.Module.WF
  infer_instance

theorem ptx_ready : ptxTranspose.WF := by decide +kernel

end PTXProof

#print axioms PTXProof.ptx_ready
#print axioms web_ready

end Library.Numerics.Fourier.Fft.Device
