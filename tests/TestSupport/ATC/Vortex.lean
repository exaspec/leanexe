module

public import TestSupport.ATC.Ground
public import Demos.ATC.VortexProof

@[expose] public section

namespace TestSupport.ATC.Vortex

open Demos.ATC.Vortex

def clock (a b c d n want : UInt64) : IO Unit :=
  verifyWords "atcVortex" "elapsed" [a,b,c,d,n] [want] [elapsed a b c d n]

def waiver (p k l dist request suggested army same successive visual reducing r : UInt64) :
    IO Unit :=
  verifyWords "atcVortex" "exception"
    [p,k,l,8,dist,request,suggested,army,same,successive,visual,reducing]
    [r] [exception p k l 8 dist request suggested army same successive visual reducing]

def cases : IO Unit := do
  for (p,g,o,x,r) in ([(1,2499,0,0,1),(1,2500,0,0,2),(1,2501,0,0,2),
      (2,699,0,0,1),(2,700,0,0,2),(2,701,0,1,1),(3,2500,0,1,1),(3,3000,0,0,2),
      (4,0,0,0,2),(5,2500,0,1,2),(6,700,0,1,1),(7,700,0,1,2),(8,0,0,0,1),
      (9,700,0,0,2),(10,1500,499,1,2),(10,1500,500,1,1),(10,1500,501,1,1),
      (10,0,0,0,1),(10,2500,500,1,2),(11,0,0,1,1),(12,0,0,0,2),(13,0,0,1,1),
      (1,0,0,2,0),(14,0,0,0,0)] : List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64)) do
    verifyWords "atcVortex" "geometry" [p,g,o,x] [r] [geometry p g o x]
  for (p,l,f,r) in ([(1,0,8,180),(1,2,3,1),(1,2,4,120),(1,4,8,1),(2,4,8,120),
      (2,0,8,1),(3,3,1,120),(4,2,5,120),(4,4,8,120),(5,0,1,240),(5,1,8,180),
      (6,4,8,180),(7,5,8,180),(7,7,8,1),(8,7,8,180),(9,4,8,180),(10,3,8,180),
      (10,0,1,240),(11,0,8,180),(12,1,1,120),(13,8,0,1),(13,4,8,120),
      (0,1,1,0),(8,9,8,0),(1,0,9,0)] : List (UInt64 × UInt64 × UInt64 × UInt64)) do
    verifyWords "atcVortex" "seconds" [p,l,f] [r] [seconds p l f]
  for n in [120,180,240] do
    clock 7 7 (n+6) (n+6) n 2
    clock 7 7 (n+7) (n+7) n 1
    clock 7 7 (n+8) (n+8) n 1
    clock 7 8 (n+7) (n+7) n 4
    clock 7 7 (n+6) (n+7) n 4
    clock 18446744073709551615 18446744073709551615 0 0 n 2
  clock 2 1 4 5 120 5
  clock 2 2 5 4 120 5
  waiver 7 1 5 600 0 0 0 0 0 0 0 2
  waiver 7 1 5 600 1 1 0 0 0 0 0 2
  waiver 7 1 5 600 1 0 0 0 0 0 0 1
  waiver 8 1 7 600 1 0 0 0 0 0 0 1
  waiver 9 1 4 600 1 0 0 0 0 0 0 2
  waiver 10 2 0 499 0 0 1 1 0 0 0 2
  waiver 10 2 0 500 0 0 0 1 0 0 0 1
  waiver 10 2 0 501 0 0 0 1 0 0 0 2
  waiver 10 2 0 500 0 0 0 0 0 0 0 2
  waiver 10 3 0 900 0 0 0 1 1 1 0 2
  waiver 10 3 2 900 0 0 0 1 1 1 0 1
  waiver 10 3 2 900 0 0 0 1 1 1 1 2
  waiver 1 1 3 900 1 0 0 1 0 0 0 2
  waiver 8 1 7 600 2 0 0 0 0 0 0 0

end TestSupport.ATC.Vortex
