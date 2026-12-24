module

public import Demos.ATC.TakeoffWeatherWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled takeoff weather tests.  Every listed function takes and returns only words and
Booleans. -/

namespace Demos.ATC.TakeoffWeather.Words

open LeanExe.Pipeline

verified_compile (exports := [scope, minima, departure, obstacle, conversion, rvrRow, visibility,
    weather121, weather125, source, straightIn, takeoff135]) compiled :=
  [bitOk, answer, partOk, scope, minima, departure, obstacle, conversion, rvrVisibility, rvrRow,
   visibility, weather121, weather125, source, straightIn, takeoff135]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.TakeoffWeather.Words.compiled.module

end Demos.ATC.TakeoffWeather.Words
