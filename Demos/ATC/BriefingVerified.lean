module

public import Demos.ATC.Briefing
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Briefing

verified_compile (exports := [source, altimeter, outbound, inbound, falling, obtain, windSource,
      timeRequest, outWeather, density, taxiRoute, shortNotice, gateTime, startup, delayArea,
      ended, frequency, milChange, urgent, formation, contact, radio, clearance, finalTraffic,
      pattern, extraInfo, fix, inWeather, forwardInfo, changed]) compiled :=
  [source, altimeter, outbound, inbound, falling, obtain, windSource, timeRequest, outWeather,
      density, taxiRoute, shortNotice, gateTime, startup, delayArea, ended, frequency,
      milChange, urgent, formation, contact, radio, clearance, finalTraffic, pattern, extraInfo,
      fix, inWeather, forwardInfo, changed]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Briefing.compiled.module

end Demos.ATC.Briefing
