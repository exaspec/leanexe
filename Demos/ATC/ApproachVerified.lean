module

public import Demos.ATC.ApproachWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled arrival call.  Each structure flattens to the tuple of its fields in
declaration order, and an act to its `Act.code`.  The flags nest four structures with 45
`Bool`s, whose `Represent` instance needs a larger instance size than the default. -/

namespace Demos.ATC.Approach

open LeanExe.Pipeline

instance : Flat Authority (Bool × Bool × Bool) :=
  ⟨fun a => (a.cleared, a.goAround, a.spent)⟩

instance : Flat Physical (Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun p => (p.crossed, p.landed, p.rolled, p.blocked, p.occupied, p.incursion, p.ended)⟩

instance : Flat Duties (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool) :=
  ⟨fun d => (d.reevaluate, d.inform, d.control, d.turn, d.hold, d.taxi, d.enter, d.ground, d.tower,
    d.readback, d.request, d.ack)⟩

instance : Flat Tests (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun f => (f.fresh, f.runway, f.runwayFirst, f.shortened, f.change, f.unseen, f.traffic,
    f.alignment, f.separation, f.luaw, f.wake, f.geometry, f.thresholdAuthority, f.threshold,
    f.authority, f.goAround, f.crossed, f.surface, f.hold, f.ident, f.readback, f.exitDuties,
    f.transfer)⟩

instance : Flat Flags (Authority × Physical × Duties × Tests) :=
  ⟨fun s => (s.authority, s.physical, s.duties, s.evidence)⟩

instance : Flat Needs (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun n => (n.shortened, n.change, n.unseen, n.traffic, n.turn, n.hold, n.taxi, n.enter,
    n.intersection)⟩

instance : Flat Says (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.runwayFirst, s.runway, s.shortened, s.change, s.unseen, s.traffic, s.hold, s.ident,
    s.correct, s.enter)⟩

instance : Flat Checks (Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun c => (c.separated, c.anticipated, c.luaw, c.wake, c.geometry, c.threshold)⟩

instance : Flat Judgment (Needs × Says × Checks) := ⟨fun j => (j.needs, j.says, j.checks)⟩

instance : Flat Status (Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.cleared, s.occupied, s.incursion, s.duty, s.released, s.evidence)⟩

instance : Flat Act UInt64 := ⟨Act.code⟩

instance : Flat Key (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun k => (k.airport, k.strip, k.aircraft, k.controller, k.operation)⟩

instance : Flat Out (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun o => (o.state, o.code, o.failed, o.status)⟩

set_option synthInstance.maxSize 1024 in
verified_compile (exports := [approach]) compiled :=
  [bit, bitAt, grp12, grp11, authorityOf, physicalOf, dutiesOf, Tests.lo, Tests.hi, testsOf,
   Tests.not, failedWord, needsOf, saysOf, checksOf, combine, pack, unpack, actOf,
   Act.endsClearance, Act.endsApproach, Act.away, Act.instructs, Act.replies, Duties.exitDue,
   Judgment.heard, assess, Tests.record, next, Tests.ok, Tests.any, Flags.status, Key.same,
   approach]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Approach.compiled.module

end Demos.ATC.Approach
