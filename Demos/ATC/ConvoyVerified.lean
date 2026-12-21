module

public import Demos.ATC.ConvoyWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled convoy checker.  The flag records pass between the listed functions as Booleans,
and the exports take and return only words. -/

namespace Demos.ATC.Convoy.Words

open LeanExe.Pipeline

instance : Flat Duty (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool) :=
  ⟨fun d => (d.opened, d.entered, d.clear, d.completed, d.cancelled, d.acknowledged, d.stopped,
    d.reported, d.occupied, d.site, d.crossed, d.malformed)⟩

instance : Flat Authority (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool × Bool) :=
  ⟨fun a => (a.inArea, a.radio, a.working, a.covered, a.closed, a.transit, a.agreement,
    a.areaAgreement, a.prior, a.conflict, a.premature, a.areaConflict)⟩

instance : Flat State (Duty × Authority × UInt64 × UInt64) :=
  ⟨fun s => (s.duty, s.authority, s.coverAirport, s.coverStrip)⟩

verified_compile (exports := [observe, findings, start, tally, verdict, details]) compiled :=
  [packDuty, unpackDuty, packAuthority, unpackAuthority, unpack, valid, takesRunway, tagOk,
   openDuty, authorized, advance, observe, bit, unresolved, unpermitted, outstanding, findings,
   start, tally, verdict, details]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Convoy.Words.compiled.module

end Demos.ATC.Convoy.Words
