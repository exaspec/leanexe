module

public import TestSupport.ATC.Ground
public import Demos.ATC.TimedFootprint

@[expose] public section

namespace TestSupport.ATC.Footprint

open Demos.ATC.Footprint

def position (b : Bounds) (expected : UInt64) : IO Unit :=
  verifyWords "atcFootprint" "footprint"
    [b.lo, b.hi, b.lineLo, b.lineHi, b.reachLo, b.reachHi, b.age, b.speed]
    [expected] [assess b]

def sample (c : Clock) (expected : UInt64 × UInt64) : IO UInt64 := do
  let out := clock c
  verifyWords "atcFootprint" "sampleAge" [c.mLo, c.mHi, c.rLo, c.rHi, c.now, c.lifetime]
    [expected.1, expected.2] [out.1, out.2]
  return out.2

def cases : IO Unit := do
  let age ← sample ⟨5,7,6,8,8,3⟩ (1,3)
  position ⟨117,119,98,100,8,10,age,2⟩ 1
  position ⟨116,119,98,100,8,10,age,2⟩ 4
  position ⟨94,100,98,100,8,10,age,2⟩ 2
  position ⟨94,101,98,100,8,10,age,2⟩ 4
  position ⟨110,110,100,100,10,10,0,2⟩ 2
  position ⟨111,111,100,100,10,10,0,2⟩ 1
  position ⟨111,110,100,100,10,10,0,2⟩ 5
  position ⟨110,111,101,100,10,10,0,2⟩ 5
  position ⟨110,111,100,100,11,10,0,2⟩ 5
  let u := (4294967295 : UInt64)
  position ⟨u,u,u,u,u,u,u,u⟩ 4
  position ⟨u,u,0,0,0,0,0,u+1⟩ 0
  position ⟨u,u+1,0,0,0,0,1,1⟩ 0
  let t := (18446744073709551615 : UInt64)
  for (c, expected) in [
      (Clock.mk 2 9 4 5 8 2, ((2,0) : UInt64 × UInt64)),
      (⟨2,9,4,5,8,3⟩, (4,0)), (⟨4,5,2,6,3,8⟩, (3,0)),
      (⟨1,2,6,9,5,9⟩, (3,0)), (⟨4,5,3,6,5,2⟩, (4,0)),
      (⟨4,5,3,6,5,0⟩, (4,0)), (⟨4,5,1,3,6,9⟩, (5,0)),
      (⟨2,1,3,4,5,9⟩, (5,0)), (⟨1,2,4,3,5,9⟩, (5,0)),
      (⟨t,t,t,t,t,0⟩, (1,0)), (⟨0,t,t,t,t,t⟩, (1,t))] do
    let _ ← sample c expected

end TestSupport.ATC.Footprint
