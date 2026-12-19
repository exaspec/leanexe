import Library.Numerics.Filters.Kalman.Compiled
import Demos.Navigation.Verified
import LeanExe.Pipeline.FileBytes

namespace Library.Numerics.Filters.Kalman.File
file_theorems libkalman compiled "../../build/kalman/libkalman.wasm" from compiled.bytes
end Library.Numerics.Filters.Kalman.File

namespace Demos.Navigation.File
file_theorems navigation compiled "../../build/kalman/navigation.wasm" from compiled.bytes
end Demos.Navigation.File
