module

public import Demos.ATC.TransferLaneCases

@[expose] public section

/-! The transfer over the verified calls of `atcApron.wasm` and `atcLane.wasm`, without new
exports.  The host keeps the words of each module as its procedure states (the host procedure of
`Demos/ATC/ApronExport.lean` and duties (1) to (3) of `Demos/ATC/LaneExport.lean`), and passes each
area observation to the apron module's calls and each event of the segment to the lane module's
calls.  At a proposal it reads the status and ramp cell words of each queued movement's party from
its apron words, makes the apron `proposal` calls for the party's entries onto the ramp and onto
the movement area, replaces the clearance word of the movement's request words by
`clearanceWord` of these words, and passes the result to the lane module's pick calls.  `Series`
states that, for every airport and every transfer history, the apron calls over its area
observations and the lane calls over its lane events agree with their specifications after every
event, and that at every proposal the apron calls give exactly the request words of the derived
requests (`derive`) that the lane calls receive; the lane calls' grant reply is then 0 exactly when
the transfer selects a movement (`grants_iff`).  The lane module's `Calls` include a
`currentBlocker` call before each proposal's pick calls, which this host procedure does not make;
the call returns only a reply, which feeds no later call.  The trusted inputs of the two modules
and of `Demos/ATC/TransferLaneSpec.lean` apply unchanged. -/

namespace Demos.ATC.TransferLane

open Wasm LeanExe.Pipeline

/-- At a proposal after the apron history `h`, the apron module's `proposal` calls for the
entries of the party of `m` onto the ramp and onto the movement area return the findings words of
the apron host's board words with code 0, and the request words of `m` with the clearance word
from these words are the words of its derived request. -/
def Derived (amod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (a : Apron.Airport)
    (h : List Apron.Fact) (m : Movement) : Prop :=
  let A := Apron.encodeAirport a
  let b := Apron.runWords a h
  Apron.Proposed amod env store A (Apron.partyWord m.party) (Apron.placeWord .ramp)
      (b.cell m.party .ramp) (b.status m.party) (b.view A .ramp) (b.disputed m.party .ramp)
      (b.findings A m.party .ramp, 0) ∧
    Apron.Proposed amod env store A (Apron.partyWord m.party) (Apron.placeWord .movement)
      (b.cell m.party .movement) (b.status m.party) (b.view A .movement)
      (b.disputed m.party .movement) (b.findings A m.party .movement, 0) ∧
    entryWords m.request.words (clearanceWord (b.status m.party) (b.cell m.party .ramp)
      (b.findings A m.party .ramp) (b.findings A m.party .movement)) = (derive a h m).words

/-- For every airport and every transfer history, newest first: the apron calls over its area
observations, oldest first, and the lane calls over its lane events, oldest first, agree with
their specifications after every event, and at every proposal the apron calls for each queued
movement give the words of its derived request. -/
def Series (amod lmod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (a : Apron.Airport) (h : List Event),
    Apron.Calls amod env store a [] Apron.WordBoard.empty (areaOf h).reverse ∧
    Lane.Calls lmod env store [] Lane.neutralState (laneOf a h).reverse ∧
    ∀ newer c q older, h = newer ++ .propose c q :: older → ∀ m ∈ q,
      Derived amod env store a (areaOf older) m

theorem derived (env : HostEnv Unit) (store : Store Unit) (a : Apron.Airport)
    (h : List Apron.Fact) (m : Movement) : Derived Apron.compiled.module env store a h m := by
  have ag := (Apron.agrees env store a h).2
  rw [← Apron.runWords_encode] at ag
  exact ⟨(ag m.party .ramp).2.2.2.1, (ag m.party .movement).2.2.2.1, requestWords_derive a h m⟩

theorem series : Series Apron.compiled.module Lane.compiled.module :=
  fun env store a _ =>
    ⟨(Apron.series env store a _).2, Lane.series env store _,
      fun _ _ _ older _ m _ => derived env store a (areaOf older) m⟩

end Demos.ATC.TransferLane
