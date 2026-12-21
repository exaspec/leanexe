module

public import TestSupport.ATC.Ground
public import Demos.ATC.Readback

@[expose] public section

namespace TestSupport.ATC.Control

open Demos.ATC.Transfer Demos.ATC.Readback

def control (s : Station) (q : Request) (expected : Station) (code : UInt64) : IO Station := do
  let out := reply s q
  verifyWords "atcControl" "handoff" [s.control, s.radio, q.action, q.source, q.target, q.facts]
    [expected.control, expected.radio, code] [out.1, out.2.1, out.2.2]
  return ⟨out.1, out.2.1⟩

def holds (key : UInt64) (events : List (Entry × UInt64)) : IO Unit := do
  let mut prior := []
  let mut state := 0
  for (e, expected) in events do
    prior := e :: prior
    unless status (reports key prior) = expected do
      throw <| IO.userError s!"Hold {key}: history disagrees at {repr e}"
    let out := update key state e
    verifyWords "atcControl" "readback" [key, state, e.key, tag e.report, facts e.report]
      [expected, 1] [out.1, out.2]
    state := out.1

def cases : IO Unit := do
  for (radio, flags, expected) in [
      (1, 3102, [2, 1, 1, 1, 1, 1]), (2, 3102, [1, 1, 1, 1, 1, 1]),
      (2, 3073, [1, 2, 2, 1, 1, 1]), (2, 345, [1, 1, 1, 2, 2, 2]),
      (2, 16384, [0, 0, 0, 0, 0, 0])] do
    let (a, b, c, d, e, f) := criteria radio 2 flags
    verifyWords "atcControl" "criteria" [radio, 2, flags] expected [a, b, c, d, e, f]
  let ramp : Station := ⟨1, 1⟩
  let freq ← control ramp ⟨0, 1, 2, 0⟩ ⟨1, 2⟩ 1
  let _ ← control freq ⟨3, 2, 0, 0⟩ freq 0
  let _ ← control freq ⟨1, 1, 2, 3096⟩ freq 0
  let _ ← control freq ⟨1, 1, 2, 3089⟩ freq 0
  let _ ← control freq ⟨1, 1, 2, 3097⟩ ⟨2, 2⟩ 1
  let ground ← control freq ⟨1, 1, 2, 3102⟩ ⟨2, 2⟩ 1
  let _ ← control ground ⟨2, 2, 3, 0⟩ ground 0
  let _ ← control ground ⟨2, 2, 3, 8192⟩ ground 1
  let _ ← control ground ⟨1, 2, 3, 25⟩ ground 0
  let _ ← control ground ⟨1, 2, 3, 4377⟩ ground 0
  let localPos ← control ground ⟨1, 2, 3, 4889⟩ ⟨3, 2⟩ 1
  let _ ← control localPos ⟨1, 2, 3, 3097⟩ localPos 0
  let _ ← control localPos ⟨3, 3, 0, 0⟩ localPos 1
  let _ ← control ground ⟨3, 2, 0, 0⟩ ground 1
  let _ ← control ground ⟨4, 2, 3, 0⟩ ground 2
  let _ ← control ground ⟨1, 2, 3, 16384⟩ ground 2
  holds 17 [(⟨17, .answer true true⟩, 0), (⟨17, .issued⟩, 1), (⟨17, .omitted⟩, 2),
    (⟨17, .request⟩, 1), (⟨17, .answer false true⟩, 2), (⟨17, .other⟩, 2),
    (⟨17, .answer true false⟩, 2), (⟨17, .answer true true⟩, 3)]
  holds 18 [(⟨18, .issued⟩, 1), (⟨17, .answer true true⟩, 1), (⟨18, .answer true true⟩, 3)]
  for (state, op, bits) in [(4, 1, 3), (1, 1, 4), (1, 2, 1), (1, 5, 0)] do
    let out := readback 17 state 17 op bits
    verifyWords "atcControl" "readback" [17, state, 17, op, bits] [state, 2] [out.1, out.2]

end TestSupport.ATC.Control
