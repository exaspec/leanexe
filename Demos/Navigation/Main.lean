import Demos.Navigation.Program

open Demos.Navigation

private def words (xs : Array Float) : String :=
  String.intercalate "," (xs.toList.map fun x => toString x.toBits)

/-- Synthetic ranging fixes. A 5 s or 10 s coast ends with an optional
known impulse before the position fix. The initial offset is 80 metres. -/
def main (args : List String) : IO Unit := do
  let raw := args.contains "--bits"
  let count := if raw then 1000 else 12
  let r : Array Float := #[4.0, 1.0, 0.0, 1.0, 4.0, 0.5, 0.0, 0.5, 4.0]
  let mut s := initial #[0.0, 80.0, 0.0, 0.0, 0.0, 0.0] 100.0 0.01
  let short := transition 0.0011 5.0
  let long := transition 0.0011 10.0
  unless raw do IO.println "step  dt  decision  radial(m)  along(m)  cross(m)"
  for k in [1:count+1] do
    let dt : Float := if k % 11 == 0 then 5.0 else 10.0
    let kick : Array Float := #[0.0, if k == 8 then 0.01 else 0.0, 0.0]
    let outlier := k % 149 == 0 || k == 6
    let missing := k % 37 == 0 || k == 4
    let z : Array Float := if missing then #[] else
      #[if outlier then 40.0 else (k % 7).toFloat * 0.25 - 0.75,
        79.5 + (k % 5).toFloat * 0.25, (k % 3).toFloat * 0.5 - 0.5]
    let f := if k % 11 == 0 then short else long
    s := advance s f 0.000001 kick r z 16.0
    if s.status != 0 then throw (IO.userError s!"status {s.status} at step {k}")
    let x := (Array.range 6).map fun i => coordinate s i.toUInt64
    unless x.all (fun a => a.status == 0) do throw (IO.userError "unavailable coordinates")
    if raw then
      let ends := x.flatMap fun a => #[a.lo, a.hi]
      let obs := if missing then "-" else words z
      IO.println s!"{k} {dt.toBits} {words kick} {obs} {s.verdict} {s.distance.lo.toBits} {s.distance.hi.toBits} {words ends} {words s.lower} {words s.upper}"
    else
      let label := if s.verdict == 1 then "update" else if s.verdict == 2 then "reject" else "coast "
      IO.println s!"{k}  {dt}  {label}  {x[0]!.lo}  {x[1]!.lo}  {x[2]!.lo}"
