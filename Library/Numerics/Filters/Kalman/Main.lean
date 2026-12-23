import Library.Numerics.Filters.Kalman.Program
import Library.Numerics.Filters.Kalman.Controller

open Library.Numerics.Filters.Kalman

/-- Sensor readings are in tenths of a degree. The variances are in squared ticks. -/
def main (args : List String) : IO Unit := do
  let mut s := start 200.0 4.0
  let mut board : UInt64 := 200
  let samples : Array UInt64 := #[202, 201, 199, 204, 206, 205, 207, 208]
  unless args == ["--bits"] do
    IO.println "sample  estimate  variance  controller"
  for z in samples do
    s := step s 1.0 4.0 z.toFloat
    board := tick board z
    if s.status != 0 then throw (IO.userError s!"filter status {s.status}")
    if args == ["--bits"] then
      IO.println s!"{z} {s.mean.lo.toBits} {s.mean.hi.toBits} {s.variance.lo.toBits} {s.variance.hi.toBits} {board}"
    else
      IO.println s!"{z}  {s.mean.lo}  {s.variance.hi}  {board}"
  let batch := run 200.0 4.0 1.0 4.0 (samples.map UInt64.toFloat)
  unless batch.status == 0 && batch.mean.lo.toBits == s.mean.lo.toBits &&
      batch.mean.hi.toBits == s.mean.hi.toBits && batch.variance.lo.toBits == s.variance.lo.toBits &&
      batch.variance.hi.toBits == s.variance.hi.toBits do
    throw (IO.userError "stream and block disagree")
