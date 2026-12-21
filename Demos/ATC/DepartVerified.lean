module

public import Demos.ATC.DepartWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled departure call.  Each structure flattens to the tuple of its fields in
declaration order, and an act to its `Act.code`. -/

namespace Demos.ATC.Depart

open LeanExe.Pipeline

instance : Flat Flags (Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.clearance, s.instructed, s.position, s.occupied, s.started, s.spent, s.conflict)⟩

instance : Flat Findings (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun f => (f.fresh, f.separation, f.outstanding, f.reason, f.need, f.safety, f.entry,
    f.authority, f.conflict)⟩

instance : Flat Judgment (Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun j => (j.separated, j.assured, j.reason, j.need, j.safety)⟩

instance : Flat Act UInt64 := ⟨Act.code⟩

instance : Flat Key (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun k => (k.airport, k.strip, k.aircraft, k.operation)⟩

instance : Flat Grades (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64) :=
  ⟨fun g => (g.fresh, g.separation, g.outstanding, g.reason, g.need, g.safety, g.entry,
    g.authority, g.conflict)⟩

verified_compile (exports := [depart]) compiled :=
  [unpack, pack, Flags.reachable, stateOk, actOf, judgmentOf, next, clearanceFresh, rollAuthority,
   entryAuthority, issueSeparation, rollSeparation, cancelSafety, assess, Findings.ok, mark,
   grades, Key.same, depart]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Depart.compiled.module

end Demos.ATC.Depart
