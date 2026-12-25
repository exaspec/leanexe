import LeanExe.Optimization.Advanced
import Verified.Memory.Close
import LeanExe.A64.Gen
import LeanExe.M7.Gen
import LeanExe.M7.Div
import LeanExe.Encoding

/-! Use each backend as a cost function on the same Wasm alternatives.
These checks compare generated instruction counts. They do not execute or
verify the native images. -/

open LeanExe.Optimization Wasm

private def m7 : Cost := fun m =>
  (LeanExe.M7.genProgram m 0 [] 0x08001000 0x20000000 0x40000000
    LeanExe.M7.udivmod64).map List.length

private def a64 (name : String) (index cap : Nat) : Cost := fun m => do
  let target ← if m.memory.isSome then pure m else do
    let entry ← Verified.Memory.leaf m index
    pure (entry.areaOutput name)
  (LeanExe.A64.genProgram target index [4096] 0x09000000 0x40080000 65536 cap .word).map List.length

private def compareCosts (label : String) (cost : Cost) (src : Module) : IO Unit := do
  let before ← IO.ofExcept (cost src)
  let full ← IO.ofExcept (cost (← IO.ofExcept (peepholes.run src)))
  let short ← IO.ofExcept (cost (← IO.ofExcept ((bodyPass compact).run src)))
  let winner ← IO.ofExcept ((byCost cost).run src)
  let after ← IO.ofExcept (cost winner)
  unless after == min before (min full short) && after < before do
    throw (IO.userError (label ++ " expected an improvement"))
  IO.println s!"{label} input {before}, all rules {full}, without shifts {short}, selected {after}"

private def readInput (name : String) : IO Module := do
  let bytes ← IO.FS.readBinFile ("build/mem-closed/" ++ name ++ ".wasm")
  IO.ofExcept ((Encoding.decode bytes).mapError fun _ => "cannot decode " ++ name)

def main : IO Unit := do
  for name in ["loop", "fib", "ceilSqrt"] do
    let m ← readInput name
    compareCosts ("M7 " ++ name) m7 m
    compareCosts ("AArch64 " ++ name) (a64 name 0 1) m
  let drone ← readInput "ceilSqrt-source"
  let cost := a64 "compute" 18 64
  compareCosts "AArch64 Drone.compute" cost drone
  let stages := [bodyPass compact, peepholes, bodyPass checkedBounds, bodyPass prepare, ranges, advanced, aliases]
  let counts ← stages.mapM fun p => IO.ofExcept ((p.run drone).bind cost)
  let best ← IO.ofExcept (((chooseStage cost).run drone).bind cost)
  let baseline ← IO.ofExcept (cost drone)
  unless best == counts.foldl min baseline do
    throw (IO.userError "unexpected AArch64 stage selection")
  IO.println s!"AArch64 Drone compact/local/bounds/loops/ranges/specialized/alias {counts}, selected {best}"
