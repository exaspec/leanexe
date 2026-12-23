module

public import DirectX86.FloatRule
public import DirectX86.RegisterStart
public import DirectX86.FromBodies
public import DirectX86.BulkBodies

@[expose] public section

namespace LeanExe.X86.Execution.Sim

theorem BodyRules.all {m : Wasm.Module} {im : Native.Image} : BodyRules m im := by
  intro α e X g _ _
  exact ⟨start_all (fun _ which => Copies.compact which),Operations.all,Results.all⟩

theorem compiler_correct : CompilerCorrect :=
  compiler_of_bodies fun _ => BodyRules.all

#print axioms BodyRules.all
#print axioms compiler_correct

end LeanExe.X86.Execution.Sim
