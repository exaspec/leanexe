module

public import Library.Numerics.Filters.Kalman.Compiled
public import Demos.Navigation.Verified
public import LeanExe.Pipeline.FileBytes

@[expose] public section

namespace Library.Numerics.Filters.Kalman.File
file_theorems libkalman compiled "../../build/kalman/libkalman.wasm" from compiled.bytes
end Library.Numerics.Filters.Kalman.File

namespace Demos.Navigation.File
file_theorems navigation compiled "../../build/kalman/navigation.wasm" from compiled.bytes
end Demos.Navigation.File
