module

public import TestSupport.ATC.Ground
public import Demos.ATC.EquipmentProof

@[expose] public section

namespace TestSupport.ATC.Equipment

open Demos.ATC.Equipment

def cases : IO Unit := do
  verifyWords "atcEquipment" "raised" [1,0,0,0,0,0,0,1] [2] [raised 1 0 0 0 0 0 0 1]
  verifyWords "atcEquipment" "raised" [1,0,0,0,0,0,0,0] [1] [raised 1 0 0 0 0 0 0 0]
  verifyWords "atcEquipment" "raised" [1,1,0,0,0,0,0,0] [2] [raised 1 1 0 0 0 0 0 0]
  verifyWords "atcEquipment" "raised" [1,0,1,1,0,0,0,1] [1] [raised 1 0 1 1 0 0 0 1]
  verifyWords "atcEquipment" "raised" [1,0,1,0,1,0,0,0] [2] [raised 1 0 1 0 1 0 0 0]
  verifyWords "atcEquipment" "raised" [1,0,1,0,1,1,0,0] [1] [raised 1 0 1 0 1 1 0 0]
  verifyWords "atcEquipment" "raised" [1,0,0,0,0,0,1,1] [1] [raised 1 0 0 0 0 0 1 1]
  verifyWords "atcEquipment" "endChoice" [0,0] [1] [endChoice 0 0]
  verifyWords "atcEquipment" "endChoice" [0,1] [2] [endChoice 0 1]
  verifyWords "atcEquipment" "endChoice" [1,1] [1] [endChoice 1 1]
  verifyWords "atcEquipment" "endChoice" [1,0] [2] [endChoice 1 0]
  verifyWords "atcEquipment" "remain" [1,1,1,0,0,0,0,0] [1] [remain 1 1 1 0 0 0 0 0]
  verifyWords "atcEquipment" "remain" [1,1,1,1,0,0,0,0] [2] [remain 1 1 1 1 0 0 0 0]
  verifyWords "atcEquipment" "remain" [1,1,1,1,0,0,0,1] [1] [remain 1 1 1 1 0 0 0 1]
  verifyWords "atcEquipment" "remain" [0,0,0,1,1,1,0,0] [2] [remain 0 0 0 1 1 1 0 0]
  verifyWords "atcEquipment" "remain" [0,0,0,1,1,0,1,1] [1] [remain 0 0 0 1 1 0 1 1]
  verifyWords "atcEquipment" "remain" [0,0,0,1,0,0,1,1] [2] [remain 0 0 0 1 0 0 1 1]
  verifyWords "atcEquipment" "cable" [1,0,0,1,0] [2] [cable 1 0 0 1 0]
  verifyWords "atcEquipment" "cable" [0,1,1,0,0] [1] [cable 0 1 1 0 0]
  verifyWords "atcEquipment" "cable" [1,0,0,1,1] [1] [cable 1 0 0 1 1]
  verifyWords "atcEquipment" "indication" [1,1] [1] [indication 1 1]
  verifyWords "atcEquipment" "indication" [1,0] [2] [indication 1 0]
  verifyWords "atcEquipment" "indication" [0,0] [1] [indication 0 0]
  verifyWords "atcEquipment" "availability" [1,0,0] [1] [availability 1 0 0]
  verifyWords "atcEquipment" "availability" [1,1,0] [2] [availability 1 1 0]
  verifyWords "atcEquipment" "availability" [1,1,1] [1] [availability 1 1 1]
  verifyWords "atcEquipment" "alarm" [0,0,1,1,0] [2] [alarm 0 0 1 1 0]
  verifyWords "atcEquipment" "alarm" [1,0,1,1,0] [1] [alarm 1 0 1 1 0]
  verifyWords "atcEquipment" "alarm" [1,1,1,1,0] [2] [alarm 1 1 1 1 0]
  verifyWords "atcEquipment" "alarm" [1,0,0,1,0] [2] [alarm 1 0 0 1 0]
  verifyWords "atcEquipment" "alarm" [0,1,0,0,1] [1] [alarm 0 1 0 0 1]
  verifyWords "atcEquipment" "monitor" [1,0] [2] [monitor 1 0]
  verifyWords "atcEquipment" "monitor" [1,1] [1] [monitor 1 1]
  verifyWords "atcEquipment" "monitor" [0,0] [1] [monitor 0 0]
  verifyWords "atcEquipment" "visible" [80,90,0] [2] [visible 80 90 0]
  verifyWords "atcEquipment" "visible" [80,90,1] [1] [visible 80 90 1]
  verifyWords "atcEquipment" "visible" [90,90,0] [1] [visible 90 90 0]
  verifyWords "atcEquipment" "visible" [105,90,0] [1] [visible 105 90 0]
  verifyWords "atcEquipment" "unreliable" [80,90,110,1,89,0,0] [1] [unreliable 80 90 110 1 89 0 0]
  verifyWords "atcEquipment" "unreliable" [80,90,110,1,90,0,0] [2] [unreliable 80 90 110 1 90 0 0]
  verifyWords "atcEquipment" "unreliable" [80,90,110,1,91,1,1] [1] [unreliable 80 90 110 1 91 1 1]
  verifyWords "atcEquipment" "unreliable" [80,90,110,0,0,0,0] [2] [unreliable 80 90 110 0 0 0 0]
  verifyWords "atcEquipment" "unreliable" [90,90,110,0,0,1,0] [2] [unreliable 90 90 110 0 0 1 0]
  verifyWords "atcEquipment" "unreliable" [110,90,110,0,0,0,0] [2] [unreliable 110 90 110 0 0 0 0]
  verifyWords "atcEquipment" "unreliable" [111,90,110,0,0,0,0] [1] [unreliable 111 90 110 0 0 0 0]

end TestSupport.ATC.Equipment
