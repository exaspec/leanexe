module

public import TestSupport.ATC.Ground
public import Demos.ATC.WindProof

@[expose] public section

namespace TestSupport.ATC.Wind

open Demos.ATC.Wind

def cases : IO Unit := do
  verifyWords "atcWind" "bulletin" [30,1229,1,0,1] [2] [bulletin 30 1229 1 0 1]
  verifyWords "atcWind" "bulletin" [30,1230,1,0,0] [1] [bulletin 30 1230 1 0 0]
  verifyWords "atcWind" "bulletin" [30,1231,0,0,0] [1] [bulletin 30 1231 0 0 0]
  verifyWords "atcWind" "bulletin" [30,30,0,1,0] [2] [bulletin 30 30 0 1 0]
  verifyWords "atcWind" "bulletin" [30,30,0,0,1] [1] [bulletin 30 30 0 0 1]
  verifyWords "atcWind" "bulletin" [30,29,1,1,0] [2] [bulletin 30 29 1 1 0]
  verifyWords "atcWind" "bulletin" [30,200,2,1,1] [0] [bulletin 30 200 2 1 1]
  verifyWords "atcWind" "bulletin" [18446744073709551611,18446744073709551615,1,0,0] [2]
    [bulletin 18446744073709551611 18446744073709551615 1 0 0]
  verifyWords "atcWind" "direct" [0,1,1] [1] [direct 0 1 1]
  verifyWords "atcWind" "direct" [0,1,0] [2] [direct 0 1 0]
  verifyWords "atcWind" "direct" [0,0,1] [2] [direct 0 0 1]
  verifyWords "atcWind" "direct" [1,0,0] [1] [direct 1 0 0]
  verifyWords "atcWind" "boundary" [0,0,1,1,0] [1] [boundary 0 0 1 1 0]
  verifyWords "atcWind" "boundary" [1,1,1,1,0] [2] [boundary 1 1 1 1 0]
  verifyWords "atcWind" "boundary" [1,1,1,1,1] [1] [boundary 1 1 1 1 1]
  verifyWords "atcWind" "boundary" [1,0,1,1,1] [2] [boundary 1 0 1 1 1]
  verifyWords "atcWind" "boundary" [0,0,1,0,1] [2] [boundary 0 0 1 0 1]
  verifyWords "atcWind" "specific" [1,0] [2] [specific 1 0]
  verifyWords "atcWind" "specific" [1,1] [1] [specific 1 1]
  verifyWords "atcWind" "specific" [0,0] [1] [specific 0 0]
  verifyWords "atcWind" "ribbon" [0,0,0,0,1,1,1] [1] [ribbon 0 0 0 0 1 1 1]
  verifyWords "atcWind" "ribbon" [0,0,0,0,1,1,0] [2] [ribbon 0 0 0 0 1 1 0]
  verifyWords "atcWind" "ribbon" [0,1,1,1,0,0,0] [2] [ribbon 0 1 1 1 0 0 0]
  verifyWords "atcWind" "ribbon" [1,1,1,1,0,0,0] [1] [ribbon 1 1 1 1 0 0 0]
  verifyWords "atcWind" "ribbon" [1,1,0,1,1,0,0] [2] [ribbon 1 1 0 1 1 0 0]
  verifyWords "atcWind" "ribbon" [1,1,1,0,0,0,0] [2] [ribbon 1 1 1 0 0 0 0]
  verifyWords "atcWind" "oriented" [0,1,0] [2] [oriented 0 1 0]
  verifyWords "atcWind" "oriented" [1,0,0] [2] [oriented 1 0 0]
  verifyWords "atcWind" "oriented" [1,1,1] [1] [oriented 1 1 1]
  verifyWords "atcWind" "oriented" [0,0,0] [1] [oriented 0 0 0]
  verifyWords "atcWind" "line" [2,0] [1] [line 2 0]
  verifyWords "atcWind" "line" [3,0] [2] [line 3 0]
  verifyWords "atcWind" "line" [3,1] [1] [line 3 1]
  verifyWords "atcWind" "line" [4,0] [0] [line 4 0]
  verifyWords "atcWind" "outage" [3,0,1,0] [2] [outage 3 0 1 0]
  verifyWords "atcWind" "outage" [3,1,1,1] [1] [outage 3 1 1 1]
  verifyWords "atcWind" "outage" [1,1,1,0] [2] [outage 1 1 1 0]
  verifyWords "atcWind" "outage" [2,0,1,0] [1] [outage 2 0 1 0]
  verifyWords "atcWind" "outage" [3,1,0,0] [1] [outage 3 1 0 0]
  verifyWords "atcWind" "instruction" [1] [2] [instruction 1]
  verifyWords "atcWind" "instruction" [0] [1] [instruction 0]
  verifyWords "atcWind" "instruction" [3] [0] [instruction 3]
  verifyWords "atcWind" "other" [0,1,1,1] [1] [other 0 1 1 1]
  verifyWords "atcWind" "other" [1,1,1,1] [2] [other 1 1 1 1]
  verifyWords "atcWind" "other" [0,0,1,1] [2] [other 0 0 1 1]
  verifyWords "atcWind" "other" [0,1,0,1] [2] [other 0 1 0 1]
  verifyWords "atcWind" "resume" [1,0,1,1,1,1] [2] [resume 1 0 1 1 1 1]
  verifyWords "atcWind" "resume" [1,1,0,0,1,1] [2] [resume 1 1 0 0 1 1]
  verifyWords "atcWind" "resume" [1,1,1,0,0,0] [1] [resume 1 1 1 0 0 0]
  verifyWords "atcWind" "resume" [1,1,0,1,0,0] [1] [resume 1 1 0 1 0 0]
  verifyWords "atcWind" "resume" [0,1,1,1,0,0] [2] [resume 0 1 1 1 0 0]
  verifyWords "atcWind" "resume" [0,1,0,0,0,1] [1] [resume 0 1 0 0 0 1]
  verifyWords "atcWind" "resume" [0,1,0,0,1,0] [1] [resume 0 1 0 0 1 0]
  verifyWords "atcWind" "resume" [0,0,1,1,1,1] [2] [resume 0 0 1 1 1 1]

end TestSupport.ATC.Wind
