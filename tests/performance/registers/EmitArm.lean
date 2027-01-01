import TestSupport.RegisterLoop.A64
import TestSupport.RegisterLoop.ArmCompiled

def main : IO Unit := do
  IO.FS.writeBinFile "build/registers/register.bin" RegisterLoop.Arm.bytes
  IO.FS.writeBinFile "build/registers/compiled.bin" RegisterLoop.ArmCompiled.bytes
