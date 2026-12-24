module

public import Demos.ATC.ApronWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The apron module: `grantVerdict`, `escortView`, `proposal`, `updateCell`, and `updateStatus`
take and return words, and call the source functions `verdict`, `escortAt`, `findings`,
`cellStep`, and `statusStep` on the decoded values.  The word structures pass as their words in
the order of their fields; the `Flat` instances of the source types serve the source functions
inside the module. -/

namespace Demos.ATC.Apron

open LeanExe.Pipeline

set_option synthInstance.maxSize 4096

instance : Flat Party UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Place UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Source UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Medium UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Item UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Kind UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Verdict UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Items (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool) :=
  ⟨fun s => (s.instruction, s.agreement, s.permission, s.available, s.ready, s.necessity, s.escort,
    s.measures, s.impractical, s.signals, s.positive)⟩

instance : Flat Parties (Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.aircraft, s.traffic, s.tug, s.escort, s.inspection, s.crew)⟩

instance : Flat Places (Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.outside, s.parking, s.ramp, s.movement, s.safety)⟩

instance : Flat Terms (Bool × Party × Place) := ⟨fun t => (t.follows, t.leader, t.scope)⟩

instance : Flat Grant (Party × Place × Item × Source × Medium × Bool × Bool × Party × Bool ×
    Bool × Bool × Place) :=
  ⟨fun g => (g.party, g.place, g.item, g.source, g.medium, g.conditional, g.follows, g.leader,
    g.distinct, g.proceed, g.holds, g.scope)⟩

instance : Flat Airport (Bool × Bool × Bool × Source × Source × Source × Source × Source × Items ×
    Parties × Parties) :=
  ⟨fun a => (a.covered, a.tower, a.procedures, a.gate, a.ramp, a.readiness, a.assignments,
    a.impracticality, a.lasting, a.checks, a.localUse)⟩

instance : Flat Status (Bool × Bool × Bool × Places) :=
  ⟨fun s => (s.radio, s.trained, s.located, s.present)⟩

instance : Flat Cell (Bool × Items × Items × Terms × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun c => (c.unresolved, c.on, c.contested, c.terms, c.steady, c.accompanied, c.complies,
    c.following, c.foreign)⟩

instance : Flat Act (Kind × Party × Place × Item × Grant × Bool) :=
  ⟨fun x => (x.kind, x.party, x.place, x.item, x.grant, x.current)⟩

instance : Flat Escort (Bool × Bool × Bool × Bool) :=
  ⟨fun e => (e.ready, e.radio, e.trained, e.here)⟩

instance : Flat Findings (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool) :=
  ⟨fun f => (f.permission, f.availability, f.readiness, f.instruction, f.procedures, f.necessity,
    f.training, f.control, f.escortAuthority, f.escortTraining, f.unknown)⟩

instance : Flat ItemsWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.instruction, s.agreement, s.permission, s.available, s.ready, s.necessity, s.escort,
    s.measures, s.impractical, s.signals, s.positive)⟩

instance : Flat PartiesWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.aircraft, s.traffic, s.tug, s.escort, s.inspection, s.crew)⟩

instance : Flat PlacesWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.outside, s.parking, s.ramp, s.movement, s.safety)⟩

instance : Flat TermsWords (UInt64 × UInt64 × UInt64) :=
  ⟨fun t => (t.follows, t.leader, t.scope)⟩

instance : Flat GrantWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun g => (g.party, g.place, g.item, g.source, g.medium, g.conditional, g.follows, g.leader,
    g.distinct, g.proceed, g.holds, g.scope)⟩

instance : Flat AirportWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × ItemsWords × PartiesWords × PartiesWords) :=
  ⟨fun a => (a.covered, a.tower, a.procedures, a.gate, a.ramp, a.readiness, a.assignments,
    a.impracticality, a.lasting, a.checks, a.localUse)⟩

instance : Flat StatusWords (UInt64 × UInt64 × UInt64 × PlacesWords) :=
  ⟨fun s => (s.radio, s.trained, s.located, s.present)⟩

instance : Flat CellWords (UInt64 × ItemsWords × ItemsWords × TermsWords × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64) :=
  ⟨fun c => (c.unresolved, c.on, c.contested, c.terms, c.steady, c.accompanied, c.complies,
    c.following, c.foreign)⟩

instance : Flat ActWords (UInt64 × UInt64 × UInt64 × UInt64 × GrantWords × UInt64) :=
  ⟨fun x => (x.kind, x.party, x.place, x.item, x.grant, x.current)⟩

instance : Flat EscortWords (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun e => (e.ready, e.radio, e.trained, e.here)⟩

instance : Flat FindingsWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun f => (f.permission, f.availability, f.readiness, f.instruction, f.procedures, f.necessity,
    f.training, f.control, f.escortAuthority, f.escortTraining, f.unknown)⟩

verified_compile (exports := [grantVerdict, escortView, proposal, updateCell, updateStatus])
    compiled :=
  [Places.has, Places.put, statusStep, Items.get, Items.mark, Items.keep, Grant.terms, cellStep,
   Parties.member, Party.flies, inForce, trusted, leads, verdict, measured, controlled, instructed,
   nonmovement, regulated, uses, unknown, findings, Findings.ready, escortAt,
   partyWord, partyOf, placeWord, placeOf, itemWord, itemOf, sourceWord, sourceOf, mediumWord,
   mediumOf, kindWord, kindOf, verdictWord, verdictOf, bit, flagOf, encodeItems, itemsOf,
   sameItems, encodeParties, partiesOf, sameParties, encodePlaces, placesOf, samePlaces,
   encodeTerms, termsOf, sameTerms, encodeGrant, grantOf, sameGrant, encodeAirport, airportOf,
   sameAirport, encodeStatus, statusOf, sameStatus, encodeCell, cellOf, sameCell, encodeAct,
   actOf, sameAct, normAct, encodeEscort, escortOf, sameEscort, encodeFindings, flagOk, partyOk,
   placeOk, verdictOk, airportOk, grantOk, statusOk, cellOk, actOk, escortOk, grantVerdict,
   escortView, proposal, updateCell, updateStatus]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Apron.compiled.module

end Demos.ATC.Apron
