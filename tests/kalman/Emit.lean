import Library.Numerics.Filters.Kalman.Master
import Demos.Navigation.Verified

def main : IO Unit := do
  for (name, m) in [("libkalman", Library.Numerics.Filters.Kalman.compiled.module),
                    ("navigation", Demos.Navigation.compiled.module)] do
    match Wasm.Encoding.encode m with
    | .ok bytes =>
      IO.FS.writeBinFile s!"build/kalman/{name}.wasm" bytes
      IO.println s!"{name} module has {bytes.size} bytes"
    | .error e => throw (IO.userError s!"Failed to encode {name} ({e})")
