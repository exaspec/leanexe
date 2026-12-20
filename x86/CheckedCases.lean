import DirectX86.ControlCompiler
import DirectX86.LoopCall
import DirectX86.RecAdd
import DirectX86.DoubleDet
import DirectX86.Madd
import LeanExe.Encoding

open LeanExe.X86 LeanExe.X86.Native LeanExe.X86.Native.Control

private def checked (m : Wasm.Module) : IO Image := do
  let src ← IO.ofExcept (Wasm.Encoding.encode m)
  let obj ← IO.ofExcept (Object.compileObject src)
  let proof ← IO.ofExcept (Object.compileChecked src)
  unless proof == obj do throw (IO.userError "checked output differs from ordinary output")
  let (_, im) ← IO.ofExcept (fromWasm src)
  return im

private def flipCodeBit (im : Image) (i : Nat) : Image :=
  {im with code := im.code.set! i (im.code[i]! ^^^ 1)}

private def dynamic : Wasm.Module :=
  let compare := Region.branch [.localGet 1, .localGet 0]
    (.plain [.localGet 2, .localGet 1, .addI64, .localSet 2])
    (.plain [.localGet 2, .localGet 1, .subI64, .localSet 2])
  let dec := Region.plain [.localGet 0, .constI64 1, .subI64, .localSet 0]
  let r := Region.iterate MulLoop.guardCode (.seq compare dec)
  {MulLoop.source with funcs := [{MulLoop.fn with body := r.program ++ MulLoop.suffix}]}

private def moving (m : Wasm.Module) (expected : Nat) : IO Unit := do
  let im ← checked m
  let fn := m.funcs[1]!
  unless combined fn && !im.verifyCall m 1 fn && (routed m im 1 fn).isSome do
    throw (IO.userError "missing structured call proof")
  let starts ← IO.ofExcept (boundaries im.code)
  let mut seen := 0
  for i in [im.entries[1]!:im.code.size] do
    if starts[i]! && im.code[i]! == 0xe8 then
      seen := seen + 1
      if (flipCodeBit im (i+1)).checkExecution m then
        throw (IO.userError s!"changed call target accepted at {i}")
  unless seen == expected do throw (IO.userError s!"expected {expected} calls, found {seen}")

def main : IO Unit := do
  moving LoopCall.source 1
  -- One call is in the guard. Both alternatives call with different operands.
  let guardCode : Wasm.Program := [.constI64 0, .localGet 0, .constI64 1, .constI64 0, .call 0]
  let choose := Region.branch [.localGet 1, .localGet 0] (.plain LoopCall.update)
    (.plain [.localGet 2, .constI64 1, .localGet 0, .call 0, .localSet 2,
      .localGet 0, .constI64 1, .subI64, .localSet 0])
  let body := (Region.iterate guardCode choose).program ++ MulLoop.suffix
  moving {LoopCall.source with funcs := [Madd.fn, {LoopCall.fn with body}]} 3
  -- A loop under two straight-line wrappers. A live operand survives
  -- the outermost CALL. The innermost loop invokes a register child.
  let wrap := fun (i : Nat) => {MulLoop.fn with body := [.constI64 1, .localGet 0,
    .localGet 1, .localGet 2, .call i, .addI64]}
  let nested := {LoopCall.source with
    funcs := [Madd.fn, LoopCall.fn, wrap 1, wrap 2]
    exports := [⟨"outer", 3⟩]}
  let tower ← checked nested
  for i in [2, 3] do
    let f := nested.funcs[i]!
    unless usesRoute nested f && (routed nested tower i f).isSome do
      throw (IO.userError s!"structured descendant at depth {i} was not certified")
  let loop ← checked dynamic
  unless loop.dynamic 0 dynamic.funcs[0]! do throw (IO.userError "nested conditional rejected")
  let im ← checked MulLoop.source
  -- The multiply-add proof exercises the same forward and backward edges.
  for offset in [0xa7, 0x144] do
    if (flipCodeBit im offset).checkExecution MulLoop.source then
      throw (IO.userError s!"damaged loop displacement accepted at {offset}")
  let calls ← checked DetPlus.source
  let some site := plan DetPlus.source calls 1 DetPlus.wrapper
    | throw (IO.userError "out-of-line call was not recovered")
  let start := site.entry + 38 + 15*DetPlus.wrapper.numParams + site.before.code.length
  for offset in [start+7, start+12, start+20] do
    if (flipCodeBit calls offset).checkExecution DetPlus.source then
      throw (IO.userError s!"damaged call window accepted at {offset}")
  if {calls with entries := calls.entries.set! 0 1}.checkExecution DetPlus.source then
    throw (IO.userError "incorrect callee entry accepted")
  let twice ← checked DoubleDet.source
  unless multiple DoubleDet.wrapper && (batch DoubleDet.source twice 1 DoubleDet.wrapper).isSome do
    throw (IO.userError "second native call was not recovered")
  -- Change only the second argument displacement, CALL or status branch.
  for offset in [580, 585, 593] do
    if (flipCodeBit twice offset).checkExecution DoubleDet.source then
      throw (IO.userError s!"damaged second call accepted at {offset}")
  let step := DoubleDet.callDet ++ [.addI64]
  let many := {DoubleDet.wrapper with body := [.constI64 1] ++ (List.replicate 6 step).flatten}
  let m := {DoubleDet.source with funcs := [Det.fn, many]}
  let several ← checked m
  unless (batch m several 1 many).isSome do throw (IO.userError "six successive calls rejected")
  -- Force a stack caller and a register-compiled three-argument child.
  let mixed := {Det.fn with typeIdx := some 1, body := [.localGet 3, .localGet 0, .localGet 1,
    .localGet 2, .call 0, .addI64]}
  let mix := {Madd.source with
    funcs := [Madd.fn, mixed]
    types := Madd.source.types ++ Det.source.types
    gcTypes := Madd.source.gcTypes ++ Det.source.gcTypes
    exports := [⟨"mixed", 1⟩]}
  let twoPaths ← checked mix
  unless needsSeries mix mixed && (batch mix twoPaths 1 mixed).isSome do
    throw (IO.userError "register temporaries in a stack caller rejected")
  -- Place the entry first so a single left-to-right pass cannot certify the chain.
  let caller := fun idx => {Det.fn with body := [.constI64 1, .localGet 0, .localGet 1,
    .localGet 2, .localGet 3, .call idx, .addI64]}
  let chain := {Det.source with funcs := [caller 1, caller 2, caller 3, Det.fn]}
  let deep ← checked chain
  unless linked chain deep 0 (caller 1) do throw (IO.userError "four nested frames rejected")
  -- The cycle cannot discharge a totality claim. Its recursive execution
  -- theorem is conditional on a successful source invocation.
  let self ← checked RecAdd.source
  unless recursive RecAdd.source RecAdd.fn && allBodies RecAdd.source self do
    throw (IO.userError "self call has no finite-depth proof")
  let pair := {RecAdd.source with funcs := [RecAdd.caller 1, RecAdd.caller 0]}
  let mutualCalls ← checked pair
  for f in pair.funcs do
    unless recursive pair f && allBodies pair mutualCalls do
      throw (IO.userError "missing mutual recursion proof")
  let flags ← IO.ofExcept (boundaries mutualCalls.code)
  let mut edges := 0
  for i in [0:mutualCalls.code.size] do
    if flags[i]! && mutualCalls.code[i]! == 0xe8 then
      edges := edges+1
      if (flipCodeBit mutualCalls (i+1)).checkExecution pair then
        throw (IO.userError s!"damaged recursive call accepted at {i}")
  unless edges == 2 do throw (IO.userError s!"expected 2 calls, found {edges}")
  let cycle := {chain with funcs := [caller 1, caller 2, caller 0]}
  let forever ← checked cycle
  if linked cycle forever 0 (caller 1) then
    throw (IO.userError "unconditional cycle accepted as total")
  IO.println "Checked native loops, call chains, recursion and damaged branch and call targets"
