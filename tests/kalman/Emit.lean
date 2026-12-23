module

public import Library.Numerics.Filters.Kalman.Master
public import Demos.Navigation.Verified
public meta import Library.Numerics.Filters.Kalman.Compiled
public meta import Demos.Navigation.Verified

@[expose] public section

def main : IO Unit := do
  for (name, m) in [("libkalman", Library.Numerics.Filters.Kalman.compiled.module),
                    ("navigation", Demos.Navigation.compiled.module)] do
    match Wasm.Encoding.encode m with
    | .ok bytes =>
      IO.FS.writeBinFile s!"build/kalman/{name}.wasm" bytes
      IO.println s!"{name} module has {bytes.size} bytes"
    | .error e => throw (IO.userError s!"Failed to encode {name} ({e})")
