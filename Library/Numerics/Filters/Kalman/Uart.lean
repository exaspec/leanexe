module

public import Library.Numerics.Filters.Kalman.Controller
public import LeanExe.Native.Requests

@[expose] public section

namespace Library.Numerics.Filters.Kalman
open LeanExe.Native

/-- One peripheral access per window. The high byte is the estimate,
the low byte the phase. Start at 200 * 256 + 3, so the first request reads
status. Consume one unsigned byte and return one byte before reading again. -/
def poll (rx tx status rxFull txMask txRoom s v : UInt64) : UInt64 × UInt64 :=
  let phase := s &&& 255
  let x := (s >>> 8) &&& 255
  let base := x <<< 8
  if phase == 0 then
    if v &&& rxFull != 0 then (base + 1, readReq rx) else (base, readReq status)
  else if phase == 1 then
    (((tick x (v &&& 255)) <<< 8) + 2, readReq status)
  else if phase == 2 then
    if v &&& txMask == txRoom then (base + 3, writeReq tx x) else (s, readReq status)
  else (base, readReq status)

def cmsdk (s v : UInt64) : UInt64 × UInt64 :=
  poll 0x1000 0x1000 0x1001 2 1 0 s v

def usart (s v : UInt64) : UInt64 × UInt64 :=
  poll 0x1209 0x120A 0x1207 0x20 0x80 0x80 s v

end Library.Numerics.Filters.Kalman
