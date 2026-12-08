module

public import Demos.LineRatingForecast.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-lineratingforecast` writes `build/verified/lineratingforecast.wasm`:
the file holds `encode compiled.module`, and it decodes to the module of `compiled.bytes`. -/

namespace Demos.LineRatingForecast.File

file_theorems lineratingforecast compiled "../../build/verified/lineratingforecast.wasm" from compiled.bytes

end Demos.LineRatingForecast.File
