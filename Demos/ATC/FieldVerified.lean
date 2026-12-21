module

public import Demos.ATC.Field
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Field

verified_compile (exports := [codes, broadcast, update, ficon, accumulation, closedIls,
      classify, braking, reading, brakeAtis, latest, weight, operatorNotice]) compiled :=
  [codes, broadcast, update, ficon, accumulation, closedIls, classify, braking, reading,
      brakeAtis, latest, weight, operatorNotice]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Field.compiled.module

end Demos.ATC.Field
