module

public import TestSupport.ATC.Ground
public import Demos.ATC.IcingProof

@[expose] public section

namespace TestSupport.ATC.Icing

open Demos.ATC.Icing

def cases : IO Unit := do
  verifyWords "atcIcing" "hazard" [1,1,0] [2] [hazard 1 1 0]
  verifyWords "atcIcing" "hazard" [1,0,1] [2] [hazard 1 0 1]
  verifyWords "atcIcing" "hazard" [0,0,1] [1] [hazard 0 0 1]
  verifyWords "atcIcing" "hazard" [1,0,0] [1] [hazard 1 0 0]
  verifyWords "atcIcing" "hazard" [0,0,2] [0] [hazard 0 0 2]
  verifyWords "atcIcing" "adhering" [0,0,0] [1] [adhering 0 0 0]
  verifyWords "atcIcing" "adhering" [0,1,0] [2] [adhering 0 1 0]
  verifyWords "atcIcing" "adhering" [0,1,1] [1] [adhering 0 1 1]
  verifyWords "atcIcing" "adhering" [1,1,1] [2] [adhering 1 1 1]
  verifyWords "atcIcing" "adhering" [1,0,0] [2] [adhering 1 0 0]
  verifyWords "atcIcing" "adhering" [2,1,1] [0] [adhering 2 1 1]
  verifyWords "atcIcing" "route" [1,1,1,1,0] [1] [route 1 1 1 1 0]
  verifyWords "atcIcing" "route" [1,1,1,0,1] [2] [route 1 1 1 0 1]
  verifyWords "atcIcing" "route" [1,1,0,1,0] [2] [route 1 1 0 1 0]
  verifyWords "atcIcing" "route" [1,0,0,0,1] [1] [route 1 0 0 0 1]
  verifyWords "atcIcing" "route" [1,0,1,1,0] [2] [route 1 0 1 1 0]
  verifyWords "atcIcing" "route" [0,0,0,0,0] [1] [route 0 0 0 0 0]
  verifyWords "atcIcing" "route" [1,0,1,1,2] [0] [route 1 0 1 1 2]
  verifyWords "atcIcing" "program" [1,1,1,1,1,1,1,1,1,1,1] [1] [program 1 1 1 1 1 1 1 1 1 1 1]
  verifyWords "atcIcing" "program" [1,1,1,1,1,1,0,1,1,1,1] [2] [program 1 1 1 1 1 1 0 1 1 1 1]
  verifyWords "atcIcing" "program" [1,1,1,1,1,1,1,1,1,1,0] [2] [program 1 1 1 1 1 1 1 1 1 1 0]
  verifyWords "atcIcing" "program" [1,1,1,1,1,1,1,1,1,1,2] [0] [program 1 1 1 1 1 1 1 1 1 1 2]
  verifyWords "atcIcing" "personnel" [1,1,1,0,1,1,1,1,1,1,1] [1] [personnel 1 1 1 0 1 1 1 1 1 1 1]
  verifyWords "atcIcing" "personnel" [1,1,0,1,1,1,1,1,1,1,1] [2] [personnel 1 1 0 1 1 1 1 1 1 1 1]
  verifyWords "atcIcing" "personnel" [0,0,0,1,1,1,1,1,1,1,1] [1] [personnel 0 0 0 1 1 1 1 1 1 1 1]
  verifyWords "atcIcing" "personnel" [0,0,0,1,1,1,1,1,1,1,0] [2] [personnel 0 0 0 1 1 1 1 1 1 1 0]
  verifyWords "atcIcing" "personnel" [0,0,0,2,1,1,1,1,1,1,1] [0] [personnel 0 0 0 2 1 1 1 1 1 1 1]
  verifyWords "atcIcing" "ordinary" [0,1,1,1,1] [1] [ordinary 0 1 1 1 1]
  verifyWords "atcIcing" "ordinary" [1,0,1,0,1] [2] [ordinary 1 0 1 0 1]
  verifyWords "atcIcing" "ordinary" [1,0,1,1,0] [2] [ordinary 1 0 1 1 0]
  verifyWords "atcIcing" "ordinary" [1,0,1,2,1] [0] [ordinary 1 0 1 2 1]
  verifyWords "atcIcing" "inspection" [0,1,299,1,0,1,1] [1] [inspection 0 1 299 1 0 1 1]
  verifyWords "atcIcing" "inspection" [0,1,300,1,0,1,1] [1] [inspection 0 1 300 1 0 1 1]
  verifyWords "atcIcing" "inspection" [0,1,301,1,0,1,1] [2] [inspection 0 1 301 1 0 1 1]
  verifyWords "atcIcing" "inspection" [0,1,299,0,1,1,1] [2] [inspection 0 1 299 0 1 1 1]
  verifyWords "atcIcing" "inspection" [1,1,300,0,1,1,1] [1] [inspection 1 1 300 0 1 1 1]
  verifyWords "atcIcing" "inspection" [1,1,300,0,0,1,1] [2] [inspection 1 1 300 0 0 1 1]
  verifyWords "atcIcing" "inspection" [1,1,299,1,0,0,1] [2] [inspection 1 1 299 1 0 0 1]
  verifyWords "atcIcing" "inspection" [1,0,0,1,0,1,1] [2] [inspection 1 0 0 1 0 1 1]
  verifyWords "atcIcing" "inspection" [1,1,18446744073709551615,1,0,1,1] [2]
    [inspection 1 1 18446744073709551615 1 0 1 1]
  verifyWords "atcIcing" "inspection" [1,1,299,1,0,1,2] [0] [inspection 1 1 299 1 0 1 2]
  verifyWords "atcIcing" "maximum" [899,900,0,0,0,0,0] [1] [maximum 899 900 0 0 0 0 0]
  verifyWords "atcIcing" "maximum" [900,900,0,0,0,0,0] [1] [maximum 900 900 0 0 0 0 0]
  verifyWords "atcIcing" "maximum" [901,900,0,0,0,0,0] [2] [maximum 901 900 0 0 0 0 0]
  verifyWords "atcIcing" "maximum" [901,900,1,0,0,0,0] [1] [maximum 901 900 1 0 0 0 0]
  verifyWords "atcIcing" "maximum" [901,900,0,1,0,0,0] [2] [maximum 901 900 0 1 0 0 0]
  verifyWords "atcIcing" "maximum" [901,900,0,1,1,0,0] [1] [maximum 901 900 0 1 1 0 0]
  verifyWords "atcIcing" "maximum" [901,900,0,0,0,1,0] [2] [maximum 901 900 0 0 0 1 0]
  verifyWords "atcIcing" "maximum" [901,900,0,0,0,1,1] [1] [maximum 901 900 0 0 0 1 1]
  verifyWords "atcIcing" "maximum" [901,900,0,0,0,1,2] [0] [maximum 901 900 0 0 0 1 2]

end TestSupport.ATC.Icing
