module

public import TestSupport.ATC.Ground
public import Demos.ATC.SignalsProof

@[expose] public section

namespace TestSupport.ATC.Signals

open Demos.ATC.Signals

def cases : IO Unit := do
  let table : List (List UInt64) :=
    [[1,4,6,8,11,12], [2,5,7,9,0,12], [3,0,6,10,11,12]]
  for row in table, i in [1:4] do
    for code in row, j in [1:7] do
      for k in [1:13] do
        let (x,y,z) := (i.toUInt64,j.toUInt64,k.toUInt64)
        verifyWords "atcSignals" "meaningOf" [x,y,z] [if z = code then 1 else 2] [meaningOf x y z]
  verifyWords "atcSignals" "meaningOf" [0,1,1] [0] [meaningOf 0 1 1]
  verifyWords "atcSignals" "meaningOf" [1,7,1] [0] [meaningOf 1 7 1]
  verifyWords "atcSignals" "meaningOf" [3,6,13] [0] [meaningOf 3 6 13]
  verifyWords "atcSignals" "communication" [1,0] [2] [communication 1 0]
  verifyWords "atcSignals" "communication" [1,1] [1] [communication 1 1]
  verifyWords "atcSignals" "communication" [0,0] [1] [communication 0 0]
  verifyWords "atcSignals" "communication" [2,1] [0] [communication 2 1]
  verifyWords "atcSignals" "warning" [1,1,0,0,0,0] [2] [warning 1 1 0 0 0 0]
  verifyWords "atcSignals" "warning" [0,1,1,0,0,0] [1] [warning 0 1 1 0 0 0]
  verifyWords "atcSignals" "warning" [0,0,1,1,0,0] [2] [warning 0 0 1 1 0 0]
  verifyWords "atcSignals" "warning" [0,0,0,0,1,0] [2] [warning 0 0 0 0 1 0]
  verifyWords "atcSignals" "warning" [1,1,0,0,0,1] [1] [warning 1 1 0 0 0 1]
  let gestures : List (List (List UInt64)) :=
    [[[1,2],[3],[7,8],[5,7]], [[4,5],[4,5],[5,6],[5,6]]]
  for rows in gestures, night in [0:2] do
    for row in rows, kind in [1:5] do
      for gesture in [1:9] do
        let (x,y,z) := (kind.toUInt64,night.toUInt64,gesture.toUInt64)
        verifyWords "atcSignals" "acknowledge" [x,y,z] [if z ∈ row then 1 else 2] [acknowledge x y z]
  verifyWords "atcSignals" "position" [0,0,1,0] [2] [position 0 0 1 0]
  verifyWords "atcSignals" "position" [0,1,1,0] [1] [position 0 1 1 0]
  verifyWords "atcSignals" "position" [0,1,0,1] [1] [position 0 1 0 1]
  verifyWords "atcSignals" "position" [1,0,0,0] [1] [position 1 0 0 0]
  verifyWords "atcSignals" "position" [0,1,0,0] [2] [position 0 1 0 0]
  verifyWords "atcSignals" "scan" [1,0,1] [2] [scan 1 0 1]
  verifyWords "atcSignals" "scan" [1,1,0] [1] [scan 1 1 0]
  verifyWords "atcSignals" "scan" [0,1,0] [2] [scan 0 1 0]
  verifyWords "atcSignals" "scan" [0,0,1] [1] [scan 0 0 1]
  verifyWords "atcSignals" "designation" [0,0] [2] [designation 0 0]
  verifyWords "atcSignals" "designation" [0,1] [1] [designation 0 1]
  verifyWords "atcSignals" "designation" [1,0] [1] [designation 1 0]
  verifyWords "atcSignals" "alignment" [49,0,1,0,0] [1] [alignment 49 0 1 0 0]
  verifyWords "atcSignals" "alignment" [50,0,1,0,0] [2] [alignment 50 0 1 0 0]
  verifyWords "atcSignals" "alignment" [51,1,0,0,0] [1] [alignment 51 1 0 0 0]
  verifyWords "atcSignals" "alignment" [49,1,0,0,0] [2] [alignment 49 1 0 0 0]
  verifyWords "atcSignals" "alignment" [50,0,0,1,0] [1] [alignment 50 0 0 1 0]
  verifyWords "atcSignals" "alignment" [51,0,0,0,1] [1] [alignment 51 0 0 0 1]
  verifyWords "atcSignals" "priority" [0,0,0] [1] [priority 0 0 0]
  verifyWords "atcSignals" "priority" [1,0,0] [2] [priority 1 0 0]
  verifyWords "atcSignals" "priority" [0,1,0] [2] [priority 0 1 0]
  verifyWords "atcSignals" "priority" [0,0,1] [2] [priority 0 0 1]
  verifyWords "atcSignals" "preference" [1,0,0,0] [2] [preference 1 0 0 0]
  verifyWords "atcSignals" "preference" [0,1,1,0] [2] [preference 0 1 1 0]
  verifyWords "atcSignals" "preference" [1,1,1,1] [1] [preference 1 1 1 1]
  verifyWords "atcSignals" "preference" [0,1,0,0] [1] [preference 0 1 0 0]
  verifyWords "atcSignals" "stol" [0,0] [2] [stol 0 0]
  verifyWords "atcSignals" "stol" [1,0] [1] [stol 1 0]
  verifyWords "atcSignals" "stol" [0,1] [1] [stol 0 1]
  verifyWords "atcSignals" "lengthReport" [1,0] [2] [lengthReport 1 0]
  verifyWords "atcSignals" "lengthReport" [1,1] [1] [lengthReport 1 1]
  verifyWords "atcSignals" "lengthReport" [0,0] [1] [lengthReport 0 0]
  verifyWords "atcSignals" "tailwind" [0,1,0] [2] [tailwind 0 1 0]
  verifyWords "atcSignals" "tailwind" [1,0,0] [2] [tailwind 1 0 0]
  verifyWords "atcSignals" "tailwind" [1,1,0] [1] [tailwind 1 1 0]
  verifyWords "atcSignals" "tailwind" [0,0,1] [1] [tailwind 0 0 1]

end TestSupport.ATC.Signals
