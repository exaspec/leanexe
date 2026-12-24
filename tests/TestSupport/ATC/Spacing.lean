module

public import TestSupport.ATC.Ground
public import Demos.ATC.SpacingProof

@[expose] public section

namespace TestSupport.ATC.Spacing

open Demos.ATC.Spacing

def runway (lead following feet airborne beyond turned landmarks rotor visual clear expected : UInt64) :
    IO Unit :=
  verifyWords "atcSpacing" "same"
    [lead,following,feet,airborne,beyond,turned,landmarks,rotor,visual,clear]
    [expected] [same lead following feet airborne beyond turned landmarks rotor visual clear]

def pair (method arrival departed past turning clear roll hold exit turningOff lahso
    willHold crossed expected : UInt64) : IO Unit :=
  verifyWords "atcSpacing" "paths"
    [method,arrival,departed,past,turning,clear,roll,hold,exit,turningOff,lahso,willHold,crossed]
    [expected] [paths method arrival departed past turning clear roll hold exit turningOff
      lahso willHold crossed]

def cases : IO Unit := do
  for (l,f,n) in ([(1,1,3000),(1,2,4500),(1,3,6000),
      (2,1,3000),(2,2,4500),(2,3,6000),
      (3,1,6000),(3,2,6000),(3,3,6000)] : List (UInt64 × UInt64 × UInt64)) do
    verifyWords "atcSpacing" "srs" [l,f] [n] [srs l f]
    runway l f (n-1) 1 0 0 1 0 0 0 2
    runway l f n 1 0 0 1 0 0 0 1
    runway l f (n+1) 1 0 0 1 0 0 0 1
    runway l f n 1 0 0 0 0 0 0 2
    runway l f n 0 0 0 1 0 0 0 2
  runway 2 1 0 1 1 0 0 0 0 0 1
  runway 2 1 0 1 0 1 0 0 0 0 1
  runway 3 1 0 1 0 0 0 1 1 0 1
  runway 3 1 0 1 0 0 0 0 1 0 2
  runway 0 1 6000 1 1 1 1 1 1 0 2
  runway 0 1 0 0 0 0 0 0 0 1 1
  runway 4 3 0 1 1 0 0 0 0 0 0
  runway 1 3 0 1 1 0 0 0 0 2 0
  for (a,b,useAid,n) in ([(999,2000,0,1),(1000,2000,0,1),(1001,2000,0,2),
      (5000,1000,0,1),(1000,1000,1,2),(0,0,2,0)] : List (UInt64 × UInt64 × UInt64 × UInt64)) do
    verifyWords "atcSpacing" "converge" [a,b,useAid] [n] [converge a b useAid]
  pair 1 0 1 1 0 0 0 0 0 0 0 0 0 1
  pair 1 0 1 0 1 0 0 0 0 0 0 0 0 1
  pair 1 0 0 1 0 1 0 0 0 0 0 0 0 2
  pair 1 1 0 0 0 1 0 0 0 0 0 0 0 1
  pair 1 1 0 0 0 0 1 1 0 0 0 0 0 1
  pair 1 1 0 0 0 0 1 0 1 0 0 0 0 1
  pair 1 1 0 0 0 0 1 0 0 1 0 0 0 1
  pair 1 1 0 0 0 0 0 1 1 1 0 0 0 2
  pair 1 1 0 1 0 0 0 0 0 0 0 0 0 1
  pair 1 1 0 0 0 0 0 0 0 0 1 0 0 1
  pair 1 1 0 0 0 0 1 0 0 0 0 1 0 2
  pair 2 1 0 0 0 0 1 0 0 0 0 1 0 1
  pair 2 1 0 0 0 0 0 0 0 0 0 1 0 2
  pair 2 1 0 1 0 0 0 0 0 0 0 0 0 1
  pair 2 1 0 0 0 0 0 0 0 0 0 0 1 1
  pair 2 0 1 0 0 0 0 0 0 0 0 0 1 1
  pair 2 0 1 0 1 0 0 0 0 0 0 0 0 1
  pair 2 0 1 1 0 0 0 0 0 0 0 0 0 2
  pair 3 0 1 0 1 0 0 0 0 0 0 0 0 0
  pair 1 1 0 0 0 0 0 0 0 0 2 0 0 0

end TestSupport.ATC.Spacing
