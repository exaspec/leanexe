import TestSupport.TranslationFile

open Wasm

def main (args : List String) : IO Unit := do
  let [name, input, output] := args | throw (IO.userError "expected EXPORT BASE OUTPUT")
  let .ok m := Encoding.decode (← IO.FS.readBinFile input)
    | throw (IO.userError "cannot decode the O3 file")
  let bytes ← IO.FS.readBinFile output
  let .ok n := Encoding.decode bytes | throw (IO.userError "cannot decode the proposed file")
  let [e] := m.exports.filter (·.name == name)
    | throw (IO.userError s!"expected one O3 export named {name}")
  if e.funcIdx < m.imports.length then throw (IO.userError s!"{name} is an import")
  unless (m.exports.filter (·.funcIdx == e.funcIdx)).length == 1 do
    throw (IO.userError s!"another export refers to {name}")
  let i := Translation.slot m name
  let some f := m.funcs[i]? | throw (IO.userError s!"missing O3 function for {name}")
  let some g := n.funcs[i]? | throw (IO.userError s!"missing proposed function for {name}")
  let before := Encoding.programInto f.body []
  if before == Encoding.programInto g.body [] then throw (IO.userError s!"unchanged body for {name}")
  if m.funcs.eraseIdx i |>.any (fun h => Encoding.programInto h.body [] == before) then
    throw (IO.userError s!"another O3 function has the same body as {name}")
  let .ok expected := Encoding.encode (Translation.update m name g.body)
    | throw (IO.userError s!"cannot encode the replacement for {name}")
  unless expected == bytes do
    throw (IO.userError s!"expected the O3 file with only the body of {name} changed")
