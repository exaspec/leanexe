module

public import TestSupport.ATC.Ground
public import Demos.ATC.Findings

@[expose] public section

namespace TestSupport.ATC.Findings

open Demos.ATC.Findings

def cases : IO Unit := do
  for p in [0, 1, 2, 3, 4, 5, 6] do
    for x in [0, 1, 2, 3, 4] do
      let expected := if p = 0 ∨ p > 5 ∨ x = 0 ∨ x > 3 then 0 else
        if p = 5 then x else if x = p then p else 4
      verifyWords "atcFindings" "combine" [p, x] [expected] [combine p x]
    for required in [0, 1, 2] do
      for prior in [1, 2, 0, 3] do
        let expected := if p = 0 ∨ p > 5 ∨ required > 1 ∨ prior = 0 ∨ prior > 2 then 0 else
          if required = 0 ∨ p = 1 then prior else 2
        verifyWords "atcFindings" "requireRow" [prior, required, p] [expected]
          [requireRow prior required p]
  for (now, due, present, reported, expected) in [
      (9, 10, 0, 0, 3), (10, 10, 0, 0, 3), (11, 10, 0, 0, 2),
      (9, 10, 1, 10, 3), (10, 10, 1, 10, 1), (11, 10, 1, 11, 2),
      (11, 10, 1, 10, 1), (10, 10, 0, 1, 0), (11, 10, 2, 1, 0)] do
    verifyWords "atcFindings" "deadline" [now, due, present, reported] [expected]
      [deadline now due present reported]

end TestSupport.ATC.Findings
