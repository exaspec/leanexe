import LeanChecker

/-! Invoke the pinned LeanChecker's exact-module replay in a fresh process for each module.
The command-line tool takes prefixes, which can select more than one module even for one name. -/
open Lean

unsafe def runReplay : IO Unit := do
  let some name ← IO.getEnv "REPLAY_MODULE" | throw (IO.userError "missing REPLAY_MODULE")
  initSearchPath (← findSysroot)
  replayFromImports name.toName

#eval runReplay
