module

public import Demos.ATC.MarkingWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Marking

open LeanExe.Pipeline

instance : Flat Sighting UInt64 := ⟨fun s => s.ctorIdx.toUInt64⟩

instance : Flat Status UInt64 := ⟨fun s => s.ctorIdx.toUInt64⟩

instance : Flat Interval (UInt64 × UInt64) := ⟨fun i => (i.lo, i.hi)⟩

instance : Flat Report (Sighting × UInt64 × UInt64 × UInt64 × UInt64 × Interval) :=
  ⟨fun r => (r.sighting, r.operation, r.airport, r.strip, r.point, r.time)⟩

instance : Flat Query (UInt64 × UInt64 × UInt64 × UInt64 × Interval) :=
  ⟨fun q => (q.operation, q.airport, q.strip, q.point, q.entry)⟩

instance : Flat Acc (Bool × Bool × Bool) := ⟨fun a => (a.inverted, a.sure, a.possible)⟩

instance : Flat StateWords (UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.inverted, s.sure, s.possible)⟩

instance : Flat QueryWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun q => (q.operation, q.airport, q.strip, q.point, q.lo, q.hi)⟩

instance : Flat ReportWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.tag, r.operation, r.airport, r.strip, r.point, r.lo, r.hi)⟩

instance : Flat ObserveReply (UInt64 × UInt64 × StateWords) := ⟨fun r => (r.id, r.code, r.state)⟩

instance : Flat ConcludeReply (UInt64 × UInt64 × UInt64) := ⟨fun r => (r.id, r.code, r.status)⟩

verified_compile (exports := [observe, conclude]) compiled :=
  [bit, isFlag, flag, stateValid, decodeState, encodeState, decodeQuery, sightingOf, decodeReport,
   Report.qualifies, Acc.absorb, Acc.finish, statusCode, observe, conclude]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Marking.compiled.module

end Demos.ATC.Marking
