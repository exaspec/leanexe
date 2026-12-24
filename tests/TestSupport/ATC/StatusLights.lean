module

public import TestSupport.ATC.Ground
public import Demos.ATC.StatusLightsProof

@[expose] public section

namespace TestSupport.ATC.StatusLights

open Demos.ATC.StatusLights

def cases : IO Unit := do
  verifyWords "atcStatusLights" "current" [1,0] [1] [current 1 0]
  verifyWords "atcStatusLights" "current" [1,1] [2] [current 1 1]
  verifyWords "atcStatusLights" "current" [0,2] [1] [current 0 2]
  verifyWords "atcStatusLights" "current" [0,0] [2] [current 0 0]
  verifyWords "atcStatusLights" "current" [2,1] [0] [current 2 1]
  verifyWords "atcStatusLights" "current" [1,3] [0] [current 1 3]
  verifyWords "atcStatusLights" "scan" [0,1,0] [1] [scan 0 1 0]
  verifyWords "atcStatusLights" "scan" [1,1,0] [2] [scan 1 1 0]
  verifyWords "atcStatusLights" "scan" [1,0,1] [2] [scan 1 0 1]
  verifyWords "atcStatusLights" "scan" [1,1,1] [1] [scan 1 1 1]
  verifyWords "atcStatusLights" "scan" [0,2,0] [0] [scan 0 2 0]
  verifyWords "atcStatusLights" "shutdown" [1,1,1,1] [1] [shutdown 1 1 1 1]
  verifyWords "atcStatusLights" "shutdown" [1,1,0,1] [2] [shutdown 1 1 0 1]
  verifyWords "atcStatusLights" "shutdown" [1,0,1,1] [2] [shutdown 1 0 1 1]
  verifyWords "atcStatusLights" "shutdown" [1,1,1,0] [2] [shutdown 1 1 1 0]
  verifyWords "atcStatusLights" "shutdown" [2,0,1,1] [0] [shutdown 2 0 1 1]
  verifyWords "atcStatusLights" "reissue" [1,1,1,1] [1] [reissue 1 1 1 1]
  verifyWords "atcStatusLights" "reissue" [1,0,1,1] [2] [reissue 1 0 1 1]
  verifyWords "atcStatusLights" "reissue" [1,1,0,1] [2] [reissue 1 1 0 1]
  verifyWords "atcStatusLights" "reissue" [1,1,1,0] [2] [reissue 1 1 1 0]
  verifyWords "atcStatusLights" "reissue" [1,1,1,3] [0] [reissue 1 1 1 3]
  verifyWords "atcStatusLights" "operational" [1,1,1] [1] [operational 1 1 1]
  verifyWords "atcStatusLights" "operational" [1,1,0] [2] [operational 1 1 0]
  verifyWords "atcStatusLights" "operational" [1,0,1] [2] [operational 1 0 1]
  verifyWords "atcStatusLights" "operational" [0,1,1] [2] [operational 0 1 1]
  verifyWords "atcStatusLights" "operational" [1,1,2] [0] [operational 1 1 2]
  verifyWords "atcStatusLights" "requested" [1,1] [1] [requested 1 1]
  verifyWords "atcStatusLights" "requested" [1,0] [2] [requested 1 0]
  verifyWords "atcStatusLights" "requested" [0,0] [1] [requested 0 0]
  verifyWords "atcStatusLights" "requested" [0,2] [0] [requested 0 2]

end TestSupport.ATC.StatusLights
