module

public import LeanExe.PTX.Build
public import LeanExe.PTX.Binary64
public import LeanExe.PTX.Writes
public import LeanExe.PTX.RoundTrip

@[expose] public section

/-! One thread per radix-two butterfly.  The input buffers hold the current row,
the full table of twiddles, and the mask and stride of this stage. -/

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX

def indexCode : List Stmt :=
  [inst (.special 0 .ctaidX), inst (.special 1 .ntidX), inst (.special 2 .tidX),
   inst (.widen 4 2), inst (.madWide 4 0 1 4)]

def pairs : List Stmt :=
  [inst (.ld 5 2 0), inst (.ld 6 2 8),
   inst (.bin64 .and 7 4 (.reg 5)), inst (.bin64 .add 8 5 (.imm 1)),
   inst (.bin64 .add 9 4 (.reg 4)), inst (.bin64 .sub 10 9 (.reg 7)),
   inst (.bin64 .add 11 10 (.reg 8)), inst (.bin64 .mulLo 12 7 (.reg 6))]

def addresses : List Stmt :=
  [inst (.bin64 .mulLo 13 10 (.imm 16)), inst (.bin64 .mulLo 14 11 (.imm 16)),
   inst (.bin64 .mulLo 15 12 (.imm 16)),
   inst (.bin64 .add 16 0 (.reg 13)), inst (.bin64 .add 17 0 (.reg 14)),
   inst (.bin64 .add 18 1 (.reg 15)),
   inst (.bin64 .add 19 3 (.reg 13)), inst (.bin64 .add 20 3 (.reg 14))]

def loadPair : List Stmt :=
  [inst (.ld 21 16 0), inst (.ld 22 16 8), inst (.ld 23 17 0),
   inst (.ld 24 17 8), inst (.ld 25 18 0), inst (.ld 26 18 8)]

def compute : List Stmt :=
  [inst (.binF64 .mul 27 23 25), inst (.binF64 .mul 28 24 26),
   inst (.binF64 .mul 29 24 25), inst (.binF64 .mul 30 23 26),
   inst (.binF64 .add 31 27 28), inst (.binF64 .sub 32 29 30),
   inst (.binF64 .add 33 21 31), inst (.binF64 .add 34 22 32),
   inst (.binF64 .sub 35 21 31), inst (.binF64 .sub 36 22 32)]

def savePair : List Stmt :=
  [inst (.st 19 0 33), inst (.st 19 8 34), inst (.st 20 0 35), inst (.st 20 8 36)]

def prepare := paramCode 0 4 ++ indexCode ++ pairs ++ addresses ++ loadPair ++ compute

def kernel : LeanExe.PTX.Module := ⟨3, 3, 37, 0, 0, prepare ++ savePair⟩

set_option maxRecDepth 10000 in
theorem wf : kernel.WF := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide +kernel⟩
  simp [kernel, prepare, paramCode, List.range_succ, indexCode, pairs, addresses, loadPair,
    compute, savePair, Stmt.ListWF, Stmt.WF, inst, Instr.WF, Src64.WF]

#print axioms wf

end Library.Numerics.Fourier.Fft.Radix
