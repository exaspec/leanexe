module

public import DirectX86.StaticState
public import DirectX86.IntegerBodies

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 80000
set_option maxHeartbeats 5000000

theorem integerOnly : Sim.Syntax.Checked sum Sim.integerOnly := by
  apply Sim.Syntax.checked (d := 128)
  decide +kernel

theorem bodies (copy : Sim.CompactInputs sum) (out : Sim.MultipleResults sum)
    (im : Native.Image) : Sim.BodyRules sum im :=
  Sim.BodyRules.integer integerOnly copy out

#print axioms integerOnly
#print axioms bodies

end LeanExe.X86.StaticSum
