import TestSupport.RegisterLoop.A64
import TestSupport.RegisterLoop.ArmCompiled
import LeanExe.Pipeline.FileBytes

namespace RegisterLoop

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def raw := binary_file% "../../../build/registers/register.bin"
def ordinary := binary_file% "../../../build/registers/compiled.bin"

theorem register : Arm.Executes raw := Arm.verify (by decide +kernel)

theorem baseline : ArmCompiled.Executes ordinary := ArmCompiled.verify (by decide +kernel)

#print axioms register
#print axioms baseline

end RegisterLoop
