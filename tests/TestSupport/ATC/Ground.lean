module

public import LeanExe.Base

@[expose] public section

namespace TestSupport.ATC

def verifyWords (program fn : String) (args expected result : List UInt64) : IO Unit := do
  unless result = expected do
    throw <| IO.userError s!"{program}.{fn} {args}: expected {expected}, obtained {result}"
  let kind := if expected.length = 1 then "i64" else
    "list:" ++ ",".intercalate (List.replicate expected.length "i64")
  let inputs := " ".intercalate (args.map fun x => s!"i64:{x}")
  IO.println s!"{program}|{fn}|{kind}|{inputs}|{" ".intercalate (expected.map toString)}|0|0"

end TestSupport.ATC
