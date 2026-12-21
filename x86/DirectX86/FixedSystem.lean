module

public import DirectX86.FixedInputs

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

open Verified.Wasi LeanExe.Wasi

variable (calls : List Call) (call : Call) (words inputs buffers : List Nat) (base : Nat)

@[x86_code] theorem locals (xs : List Nat) : Code (xs.map fun i => .localGet (base + i)) :=
  each (fun _ => simple rfl rfl)

@[x86_code] theorem vector (handle : Nat) (offset : Option Nat) :
    Code (iovecLowerCode handle offset) := by
  cases offset <;> exact ⟨1,rfl⟩

@[x86_code] theorem fill (root : Nat) : Code (fillTailCode root base) := ⟨4,rfl⟩

@[x86_code] theorem window (root start count target : Nat) :
    Code (windowCode root start count target) := ⟨2,rfl⟩

@[x86_code] theorem fillCount (n : Nat) : Code (fillCountCode n base) := by
  unfold fillCountCode
  split <;> exact ⟨2,rfl⟩

@[x86_code] theorem sysRecord : Code (sysRecordCodeWith calls call words inputs base) := by
  unfold sysRecordCodeWith
  split <;> simp only [sysRecordCallCodeWith, x86_code]

@[x86_code] theorem sysPoll : Code (sysPollCodeWith calls call words base) := by
  unfold sysPollCodeWith
  split <;> simp only [sysPollCallCodeWith, x86_code]

@[x86_code] theorem sys (form : SysForm) :
    Code (sysInputsCodeWith calls call form words inputs buffers base) := by
  cases form with
  | flat _ bytes =>
    cases bytes <;> simp only [sysInputsCodeWith, sysFlatInputsCodeWith,
      sysFlatCallInputsCodeWith, sysFlatFillCodeWith, x86_code]
  | reported =>
    simp only [sysInputsCodeWith, sysReportedCodeWith, sysReportedSizesCodeWith,
      sysReportedBlockCodeWith, hiddenAddressCode, discardReadCodeWith, x86_code]
  | iovecRead =>
    simp only [sysInputsCodeWith, sysIovecReadCodeWith, sysIovecReadCallCodeWith,
      iovecRejectCode, metadataCode, readCountCode, minCode, x86_code]
  | iovecWrite =>
    simp only [sysInputsCodeWith, sysIovecWindowCodeWith, sysIovecWriteCodeWith,
      sysIovecWriteCallCodeWith, iovecRejectCode, metadataCode, x86_code]
  | _ => simp only [sysInputsCodeWith, x86_code]

#print axioms sys

end LeanExe.X86.Execution.Sim.Fixed
