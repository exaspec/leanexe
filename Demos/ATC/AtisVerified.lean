module

public import Demos.ATC.Atis
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Atis

verified_compile (exports := [letter, recording, replaceMessage, update, confirm, direct, item,
      rapidChange, sky, runways, shortened, reminder, issueInfo, illumination,
      alert]) compiled :=
  [letter, recording, replaceMessage, update, confirm, direct, item, rapidChange, sky, runways,
      shortened, reminder, issueInfo, illumination, alert]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Atis.compiled.module

end Demos.ATC.Atis
