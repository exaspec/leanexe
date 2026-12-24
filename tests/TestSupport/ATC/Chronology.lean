module

public import TestSupport.ATC.Ground
public import Demos.ATC.ChronologyProof

@[expose] public section

namespace TestSupport.ATC.Chronology

open Demos.ATC.Chronology

def cases : IO Unit := do
  verifyWords "atcChronology" "possible" [10,9,0] [2] [possible 10 9 0]
  verifyWords "atcChronology" "possible" [10,10,0] [1] [possible 10 10 0]
  verifyWords "atcChronology" "possible" [10,10,1] [2] [possible 10 10 1]
  verifyWords "atcChronology" "possible" [9,10,1] [1] [possible 9 10 1]
  verifyWords "atcChronology" "possible" [0,0,2] [0] [possible 0 0 2]
  verifyWords "atcChronology" "possible" [18446744073709551615,18446744073709551615,0] [1]
    [possible 18446744073709551615 18446744073709551615 0]
  verifyWords "atcChronology" "possible" [18446744073709551615,18446744073709551615,1] [2]
    [possible 18446744073709551615 18446744073709551615 1]
  verifyWords "atcChronology" "possible" [0,18446744073709551615,1] [1]
    [possible 0 18446744073709551615 1]
  verifyWords "atcChronology" "assignable" [10,0,11,1] [1] [assignable 10 0 11 1]
  verifyWords "atcChronology" "assignable" [10,11,10,0] [2] [assignable 10 11 10 0]
  verifyWords "atcChronology" "assignable" [10,9,10,0] [1] [assignable 10 9 10 0]
  verifyWords "atcChronology" "assignable" [10,10,10,1] [2] [assignable 10 10 10 1]
  verifyWords "atcChronology" "assignable" [10,9,12,3] [0] [assignable 10 9 12 3]

end TestSupport.ATC.Chronology
