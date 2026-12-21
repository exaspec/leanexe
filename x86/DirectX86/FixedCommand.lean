module

public import DirectX86.FixedSystem
public import Verified.Wasi.Program

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

open Verified.Wasi

variable {S : List Sig} {E : List EffectSig} {Γ : List Ty} {r : ResultTy}
    {calls : List LeanExe.Wasi.Call} {source : Wasm.Module} {pool : Bytes.LiteralPool}

@[x86_code] theorem readFill (i root start count base : Nat) :
    Code (readFillCode i root start count base) := ⟨4,rfl⟩

@[x86_code] theorem readAll (base : Nat) :
    Code (readAllCodeWith calls base) := ⟨8,rfl⟩

@[x86_code] theorem pairRelease (a b : Ty) (mode : Mode) (base : Nat) (x y : Bool) :
    Code (letPairReleaseCode a b mode base x y) := by
  simp only [letPairReleaseCode, x86_code]

@[x86_code] theorem command (h : Nat) (slots : List Slot) (base : Nat) (live : Nat → Bool)
    (v : Command S E Γ r) :
    Code (v.codeWith calls source h slots base live pool) := by
  induction v generalizing slots base live with
  | @bind _ kind _ _ _ _ _ => cases kind <;> simp only [Command.codeWith, x86_code, *]
  | sys _ _ _ _ buffers => cases buffers <;> simp only [Command.codeWith, x86_code]
  | exit => simp only [Command.codeWith, exitCode, x86_code]
  | _ => simp only [Command.codeWith, x86_code, *]

theorem effect (f : EffectFunc S E) (idx : Nat) :
    Code (f.functionWith calls source idx pool).body := by
  simp only [EffectFunc.functionWith_body, x86_code]

theorem effects (p : EffectProg S E) :
    Bodies (p.functionsWith calls source pool) := by
  induction p with
  | nil => exact fun _ h => nomatch h
  | cons _ _ ih => exact ih.append (single (effect ..))

theorem entry (e : EffectEntry E) (idx : Nat) :
    Code (e.functionWith calls source idx).body := by
  simp only [EffectEntry.functionWith, x86_code]
  exact ⟨each fun _ => simple rfl rfl, each fun _ => simple rfl rfl⟩

theorem start (e : EffectMain E) (idx : Nat) :
    Code (e.functionWith calls source idx).body := by
  simp only [EffectMain.functionWith, x86_code]
  exact each fun _ => simple rfl rfl

theorem wasi (ok : Syntax.Checked source fixedWidth) (p : EffectProg S E)
    (entries : List (EffectEntry E)) (main : Option (EffectMain E)) :
    Syntax.Checked (compileCalls calls source p entries main pool) fixedWidth := by
  cases main with
  | none =>
    refine assemble (calls := calls) ok (extra := p.callableExtensionWith calls source entries pool)
      ((effects p).append ?_)
    exact indexed entries _ (fun _ _ => entry ..)
  | some e =>
    exact assemble (calls := calls) ok (extra := p.commandExtensionWith calls source e pool)
      ((effects p).append (single (start ..)))

#print axioms command
#print axioms wasi

end LeanExe.X86.Execution.Sim.Fixed
