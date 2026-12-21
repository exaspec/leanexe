module

public import DirectX86.FixedProgram
public import Verified.Wasi.Wrappers

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

open Verified.Wasi

variable {source : Wasm.Module} {calls : List LeanExe.Wasi.Call}

theorem relocated (d : Nat) (p : Program) :
    Syntax.check fixedWidth d (Relocation.programWith calls p) = Syntax.check fixedWidth d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [Syntax.check, Syntax.check]
    induction p with
    | nil => rfl
    | cons op rest tail =>
      rw [Relocation.programWith_cons, List.all_cons, List.all_cons, tail]
      unfold Relocation.instructionWith
      split <;> first | rfl | simp only [fixedWidth, Depth.permits, ih]

@[x86_code] theorem relocate (p : Program) :
    Code (Relocation.programWith calls p) ↔ Code p := by
  simp only [Code, Syntax.Code, relocated]

theorem original (ok : Syntax.Checked source fixedWidth) :
    Bodies (source.funcs.map (Relocation.functionWith calls)) := by
  intro f mem
  obtain ⟨g,hit,rfl⟩ := List.mem_map.mp mem
  exact (relocate _).mpr (ok _ hit)

theorem assemble (ok : Syntax.Checked source fixedWidth) {extra : Wasi.Module.Extension}
    (next : Bodies extra.funcs) :
    Syntax.Checked (Wasi.Module.assembleWith calls source
      (Wrappers.extensionWith calls source extra)) fixedWidth := by
  refine (original ok).append (Bodies.append ?_ next)
  intro f mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨2,rfl⟩

#print axioms assemble

end LeanExe.X86.Execution.Sim.Fixed
