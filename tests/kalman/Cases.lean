import Library.Numerics.Filters.Kalman.Program
import Library.Numerics.Filters.Kalman.Uart
import Demos.Navigation.Program

open Library.Numerics.Filters.Kalman LeanExe.Native Demos.Navigation

private def requireOk (test : Bool) (label : String) : IO Unit := do
  unless test do throw (IO.userError label)

private def uart (f : UInt64 → UInt64 → UInt64 × UInt64)
    (rx tx status ready busy room : UInt64) : IO String := do
  let mut s : UInt64 := 51203
  let mut x : UInt64 := 200
  let mut replies := #[]
  let samples : List UInt64 := [202, 201, 199, 204, 206, 205, 207, 208, 0, 255, 0]
  for z in samples ++ (List.range 256).map Nat.toUInt64 do
    let (a, ar) := f s 0
    requireOk (ar == readReq status && f a 0 == (a, ar)) "receive polling"
    let (b, br) := f a ready
    requireOk (br == readReq rx) "receive request"
    let (c, cr) := f b z
    requireOk (cr == readReq status && f c busy == (c, cr)) "transmit polling"
    let (d, dr) := f c room
    x := tick x z
    requireOk (dr == writeReq tx x && d == x * 256 + 3) "transmitted estimate"
    s := d
    replies := replies.push (toString (dr &&& 0xffffffff))
  return String.intercalate " " replies.toList

def main : IO Unit := do
  let c ← uart cmsdk 0x1000 0x1000 0x1001 2 1 0
  let u ← uart usart 0x1209 0x120A 0x1207 0x20 0 0x80
  IO.FS.writeFile "build/kalman/uart.txt" s!"cmsdk {c}\nusart {u}\n"
  let nan := Float.ofBits 0x7ff8000000000000
  let maxF := Float.ofBits 0x7fefffffffffffff
  let s := start 0.0 1.0
  requireOk ((start nan 0.0).status == 1 && (start 0.0 (-1.0)).status == 1) "bad prior"
  requireOk ((step s (-1.0) 4.0 1.0).status == 1 && (step s 1.0 0.0 1.0).status == 1)
    "bad scalar noise"
  requireOk ((run 0.0 1.0 1.0 1.0 #[nan, 2.0]).status == 1) "sticky failure"
  requireOk ((step (start 0.0 maxF) maxF 1.0 0.0).status == 2) "overflow"
  requireOk ((run 7.0 0.0 0.0 1.0 #[]).mean.lo == 7.0) "empty run"
  requireOk ((step (start 7.0 0.0) 0.0 1.0 9.0).variance.lo == 0.0) "zero variance"
  let mut long := start 0.0 1.0
  for _ in [:10000] do
    long := step long 1.0 1.0 2.0
    requireOk (long.status == 0 && long.variance.lo > 0.0) "positive variance"
  requireOk (long.status == 0 && long.variance.lo > 0.61 &&
    long.variance.hi - long.variance.lo < 1.0e-13 && long.mean.lo ≤ 2.0 &&
    2.0 ≤ long.mean.hi && long.mean.hi - long.mean.lo < 1.0e-12) "long scalar run"
  let a := initial #[0.0, 0.0, 0.0, 0.0, 0.0, 0.0] 1.0 1.0
  let zero := #[0.0, 0.0, 0.0]
  let id3 := #[1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0]
  let singular := id3.set! 8 0.0
  let asymmetric := id3.set! 1 0.5
  let move := fun r z g => navigate a 0.0011 10.0 0.0 zero r z g
  requireOk ((move singular zero 1.0).status == 1 && (move asymmetric zero 1.0).status == 1)
    "invalid covariance"
  requireOk ((move id3 #[nan, 0.0, 0.0] 1.0).status == 1 && (move id3 #[1.0] 1.0).status == 1)
    "invalid fix"
  let edge := move id3 zero 0.0
  requireOk (edge.status == 3 && edge.lower == a.lower && edge.upper == a.upper) "ambiguous gate"
  let coast := move #[] #[] 1.0
  let reject := move id3 #[1.0e5, 0.0, 0.0] 1.0
  requireOk (coast.status == 0 && coast.verdict == 0 && reject.status == 0 &&
    reject.verdict == 2 && coast.lower == reject.lower && coast.upper == reject.upper)
    "outlier and coast"
  requireOk ((navigate a 0.0 10.0 0.0 zero id3 zero 1.0).status == 1) "mean motion"
  requireOk ((coordinate a 6).status != 0 && (coordinate a 0).status == 0) "state index"
  IO.println "Kalman boundary, long-run and UART cases passed."
