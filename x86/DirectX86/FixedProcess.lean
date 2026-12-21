module

public import DirectX86.FixedCommand
public import Verified.Wasi.ProcessCode

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

open Verified.Wasi

variable {S : List Sig} {E : List EffectSig} {Γ : List Ty} {r : ResultTy}
    {calls : List LeanExe.Wasi.Call} {source : Wasm.Module} {pool : Bytes.LiteralPool}

@[x86_code] theorem roots (delta : Nat) (state : Ty) (loc : Nat) :
    Code (relocateCode delta state loc) := by
  induction state generalizing loc <;> simp only [relocateCode, x86_code, *]

@[x86_code] theorem cost (state : Ty) (loc : Nat) : Code (copyCostCode state loc) := by
  induction state generalizing loc <;> simp only [copyCostCode, x86_code, *]

@[x86_code] theorem move (dst src n i : Nat) : Code (moveCode dst src n i) := ⟨3,rfl⟩

@[x86_code] theorem compact (state : Ty) : Code (processCompaction state) := by
  simp only [processCompaction, compactCode, x86_code]

theorem processEntry (e : ProcessEntry E) (idx : Nat) :
    Code (e.functionWith calls source idx).body := by
  simp only [ProcessEntry.functionWith, ProcessEntry.iterationWith, processCompactWhen, x86_code]

theorem process (ok : Syntax.Checked source fixedWidth) (p : EffectProg S E)
    (e : ProcessEntry E) :
    Syntax.Checked (compileProcessWith calls source p e pool) fixedWidth :=
  assemble (calls := calls) ok (extra := e.extensionWith calls source p pool)
    ((effects p).append (single (processEntry ..)))

#print axioms process

end LeanExe.X86.Execution.Sim.Fixed
