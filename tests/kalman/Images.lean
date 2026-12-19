module

public import TestSupport.M7.Kalman
public meta import TestSupport.M7.Kalman

@[expose] public section

open TestSupport.M7.Kalman

def main : IO Unit := do
  for (name, result) in [("cmsdk", qemuImage), ("usart3", boardImage)] do
    match result with
    | .ok bytes =>
      IO.FS.writeBinFile s!"build/kalman/{name}.bin" (ByteArray.mk bytes.toArray)
      IO.println s!"{name} image has {bytes.length} bytes"
    | .error e => throw (IO.userError e)
