module

public import Demos.ATC.ArrivalCheck
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled arrival checker.  The flags pass between the listed functions as eleven
Booleans, and the exports `observe` and `assess` take and return only words. -/

namespace Demos.ATC.Arrival

open LeanExe.Pipeline

instance :
    Flat Flags (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.marked, s.completed, s.threshold, s.ahead, s.passed, s.rolled, s.assured, s.lahso,
    s.beyond, s.informed, s.rejected)⟩

verified_compile (exports := [observe, assess]) compiled :=
  [unpack, pack, Flags.consistent, valid, advance, observe, grade, assess]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Arrival.compiled.module

end Demos.ATC.Arrival
