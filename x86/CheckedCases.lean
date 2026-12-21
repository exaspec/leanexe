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

-- A valid SETcc with the opposite condition still decodes and fits the
-- interval. The execution check has to identify the source comparison.
private def guardCases : IO Unit := do
  let cases : List Condition := [.zero, .binary .eq, .binary .ne, .binary .ult,
    .binary .ule, .binary .uge, .binary .slt, .binary .sle]
  for pred in cases do
    let g : Wasm.Program := match pred with
      | .zero => [.localGet 0]
      | .binary _ => [.constI64 0, .localGet 0]
    let simple := Region.iterate g (.plain MulLoop.update) pred
    let single := {MulLoop.fn with body := simple.program ++ MulLoop.suffix}
    let plain ← checked {MulLoop.source with funcs := [single]}
    unless plain.dynamic 0 single do throw (IO.userError "loop comparison rejected")
    let branch := Region.branch g (.plain LoopCall.update) (.plain MulLoop.update) pred
    let loop := Region.iterate g branch pred
    let fn := {LoopCall.fn with body := loop.program ++ MulLoop.suffix}
    let m := {LoopCall.source with funcs := [Madd.fn, fn]}
    let im ← checked m
    unless (routed m im 1 fn).isSome do throw (IO.userError "guard with native calls rejected")
    let starts ← IO.ofExcept (boundaries im.code)
    let mut seen := 0
    for i in [im.entries[1]!:im.code.size-2] do
      if starts[i]! && im.code[i]! == 0x0f && im.code[i+1]! &&& 0xf0 == 0x90 &&
          im.code[i+2]! == 0xc0 then
        seen := seen+1
        let changed := flipCodeBit im (i+1)
        let after ← IO.ofExcept (boundaries changed.code)
        unless after == starts do throw (IO.userError "SETcc mutation changed instruction size")
        if changed.checkExecution m then
          throw (IO.userError s!"wrong SETcc accepted at {i}")
    unless seen == 2 do throw (IO.userError s!"expected two comparisons, saw {seen}")

-- Both return arms produce a word. The first contains another choice,
-- the second a call. Drop the call from either arm to test both layouts.
private def returnCases : IO Unit := do
  let signed : Condition := .binary .slt
  let localArm : Wasm.Program := [.localGet 3]
  let callArm : Wasm.Program := [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .call 0]
  let branch := fun x y => choice [.localGet 0, .localGet 1] x y signed [.i64]
  for (left, right) in [(callArm, localArm), (localArm, callArm), (localArm, localArm)] do
    let inner := choice [.localGet 2] left [.constI64 9] .zero [.i64]
    let fn := {Det.fn with body := branch inner right}
    let m := {Det.source with funcs := [Det.fn, fn], exports := [⟨"choose", 1⟩]}
    let im ← checked m
    unless usesRoute m fn && (routed m im 1 fn).isSome do
      throw (IO.userError "result path rejected")
    let starts ← IO.ofExcept (boundaries im.code)
    let mut seen := 0
    for i in [im.entries[1]!:im.code.size] do
      if starts[i]! && im.code[i]! == 0xe8 then
        seen := seen + 1
        if (flipCodeBit im (i+1)).checkExecution m then
          throw (IO.userError "damaged call in return arm accepted")
    unless seen == (if hasCalls (left ++ right) then 1 else 0) do
      throw (IO.userError "missing return arm call")
  let expr := choice [.localGet 0] [.localGet 2]
    [.localGet 1, .localGet 0, .constI64 1, .subI64, .localGet 1, .localGet 2,
      .call 0, .addI64] .zero [.i64]
  let recur := {RecAdd.fn with body := expr}
  let m := {RecAdd.source with funcs := [recur]}
  let im ← checked m
  unless recursive m recur && (inspectRoute m im 0 recur).isSome do
    throw (IO.userError "self call in a result arm rejected")

-- Four parameters force the general stack path. Keep an operand below
-- the two being shifted, then combine the result with it.
private def shiftCases : IO Unit := do
  let ops : List Wasm.Instruction := [.shlI64, .shrUI64, .shrSI64]
  let fns := ops.map fun op => {Det.fn with
    body :=
      [.localGet 2, .localGet 0, .localGet 1, op, .xorI64]}
  let m := {Det.source with
    funcs := fns
    exports := [⟨"left", 0⟩, ⟨"logical", 1⟩, ⟨"signed", 2⟩]}
  let im ← checked m
  unless im.verifyCalls m do throw (IO.userError "missing total shift proof")
  let starts ← IO.ofExcept (boundaries im.code)
  let mut seen := 0
  for i in [0:im.code.size-2] do
    if starts[i]! && im.code[i]! == 0x48 && im.code[i+1]! == 0xd3 then
      seen := seen+1
      let modrm := if im.code[i+2]! == 0xe8 then 0xf8 else 0xe8
      let other := {im with code := im.code.set! (i+2) modrm}
      let still ← IO.ofExcept (boundaries other.code)
      if still != starts || other.checkExecution m then
        throw (IO.userError "replacement shift should decode and fail validation")
  unless seen == 3 do throw (IO.userError s!"expected three shifts, saw {seen}")

-- A branch to the function label consumes the depth of both enclosing
-- conditionals. An explicit return reaches the same PC immediately.
private def exitCases : IO Unit := do
  let callee : Wasm.Program := [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .call 0]
  let inner := choice [.localGet 2] (callee ++ [.ret, .unreachable])
    [.localGet 1, .br 2] .zero [.i64]
  let nested := choice [.localGet 0] inner [.localGet 3] .zero [.i64]
  for (body, count) in [(nested, 4), (callee ++ [.ret], 1), (callee ++ [.br 0], 1)] do
    let fn := {Det.fn with body}
    let m := {Det.source with funcs := [Det.fn, fn], exports := [⟨"leave", 1⟩]}
    let im ← checked m
    unless usesRoute m fn && (routed m im 1 fn).isSome do
      throw (IO.userError "function exit rejected")
    let starts ← IO.ofExcept (boundaries im.code)
    let mut jumps := 0
    let mut calls := 0
    for i in [im.entries[1]!:im.code.size] do
      unless starts[i]! do continue
      if im.code[i]! == 0xe8 then calls := calls+1
      if im.code[i]! == 0xe9 && jumps < count then
        jumps := jumps+1
        if (flipCodeBit im (i+1)).checkExecution m then
          throw (IO.userError s!"changed function exit or join accepted at {i}")
    unless calls == 1 && jumps == count do
      throw (IO.userError s!"expected one call and {count} jumps, got {calls} and {jumps}")

-- An empty parameter vector still needs one native result slot. Place a
-- live word below it and use both a register and a stack callee.
private def zeroArity : IO Unit := do
  let ty : Wasm.FuncType := ⟨[], [.i64]⟩
  let wrap := {Det.fn with body := [.localGet 2, .call 0, .addI64]}
  let leaf : Wasm.Function :=
    { params := [], results := [.i64], typeIdx := some 1, body := [.constI64 37] }
  let stacked := {leaf with body := [.constI64 74, .constI64 1, .shrSI64, .ret]}
  for (child, register) in [(leaf, true), (stacked, false)] do
    let m := {Det.source with
      funcs := [child, wrap]
      types := Det.source.types ++ [ty]
      gcTypes := Det.source.gcTypes ++ [{comp := .func ty}]
      exports := [⟨"plus", 1⟩]}
    let im ← checked m
    unless (selected m 0 0).isSome == register do
      throw (IO.userError "wrong callee path")
    unless !im.verifyCall m 1 wrap && needsSeries m wrap do
      throw (IO.userError "expected zero-argument native call")
    let starts ← IO.ofExcept (boundaries im.code)
    let mut sites := 0
    for i in [im.entries[1]!:im.code.size] do
      if starts[i]! && im.code[i]! == 0xe8 then
        sites := sites+1
        if (flipCodeBit im (i-4)).checkExecution m then
          throw (IO.userError "incorrect result slot accepted")
    unless sites == 1 do throw (IO.userError "missing zero-argument call")

-- Read the first local before assigning it. Keep the second one live
-- across every iteration, including a native call in the loop.
private def localCases : IO Unit := do
  let update : Wasm.Program := [.localGet 1, .constI64 1, .localGet 3, .call 0, .localSet 3,
    .localGet 0, .constI64 1, .subI64, .localSet 0]
  let body : Wasm.Program := [.localGet 2, .localSet 4] ++
    (Region.loop MulLoop.guardCode update).program ++ [.localGet 3, .localGet 4, .addI64, .ret]
  let fn := {LoopCall.fn with locals := [.i64, .i64], body}
  let m := {LoopCall.source with funcs := [Madd.fn, fn]}
  let im ← checked m
  unless (routed m im 1 fn).isSome && !im.verifyCall m 1 fn do
    throw (IO.userError "stack locals missing from loop")
  let beginInit := im.entries[1]! + 38 + 15*fn.numParams
  for i in [beginInit+2, beginInit+14, beginInit+18+2, beginInit+18+14, im.code.size-60+4] do
    if (flipCodeBit im i).checkExecution m then
      throw (IO.userError s!"changed initializer or result displacement accepted at {i}")
  let recursiveBody : Wasm.Program := [.localGet 2, .localSet 3] ++ choice MulLoop.guardCode
    [.localGet 3, .ret] (RecAdd.more 0 ++ MulLoop.suffix) (.binary .uge) [.i64]
  let self := {RecAdd.fn with locals := [.i64], body := recursiveBody}
  let recursiveModule := {RecAdd.source with funcs := [self]}
  let recursiveImage ← checked recursiveModule
  unless recursive recursiveModule self && allBodies recursiveModule recursiveImage do
    throw (IO.userError "recursive frame with local was rejected")
  let manyParams : Wasm.Function := { Det.fn with
    params := List.replicate 9 .i64
    body := [.localGet 8, .localGet 0, .subI64] }
  let ty : Wasm.FuncType := ⟨manyParams.params, manyParams.results⟩
  let wide : Wasm.Module :=
    { funcs := [manyParams], types := [ty], gcTypes := [{ comp := .func ty }]
      exports := [⟨"wide", 0⟩] }
  let wideImage ← checked wide
  unless wideImage.verifyCall wide 0 manyParams do
    throw (IO.userError "nine-argument call rejected")
  let edge := {Det.fn with locals := List.replicate 60 .i64, body := [.localGet 63]}
  let last := {Det.source with funcs := [edge]}
  let lastImage ← checked last
  unless (routed last lastImage 0 edge).isSome do
    throw (IO.userError "last fixed-displacement local rejected")

-- The first two legal labels have different continuations. Both addresses
-- decode and a branch at either one could return the same value.
private def labelCases : IO Unit := do
  let atDepth := fun (depth : Nat) =>
    let call : Wasm.Program := [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .call 0]
    let inner := choice [.localGet 1] (call ++ [.br depth, .unreachable])
      [.localGet 2, .br 0] .zero [.i64]
    let outer := choice [.localGet 0] inner [.localGet 3, .ret] .zero [.i64]
    let fn := {Det.fn with body := [.block 0 1 outer [] [.i64]]}
    {Det.source with funcs := [Det.fn, fn], exports := [⟨"branch", 1⟩]}
  let a ← checked (atDepth 0)
  let b ← checked (atDepth 1)
  if a.checkExecution (atDepth 1) || b.checkExecution (atDepth 0) then
    throw (IO.userError "branch to a different valid label accepted")
  for depth in [2,3] do
    discard <| checked (atDepth depth)
  let bare := {Det.fn with body := [.block 0 1 [.localGet 2, .br 0] [] [.i64]]}
  discard <| checked {Det.source with funcs := [bare]}

private def guardedCases : IO Unit := do
  let call : Wasm.Program := [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .call 0]
  let set : Wasm.Program := call ++ [.localSet 3]
  let guarded := Region.guarded [.localGet 0] (.plain set) .zero
  let again := Region.guarded call (.scope guarded) .zero
  let body := (Region.scope again).program ++ [.localGet 3]
  let fn := {Det.fn with body}
  let m := {Det.source with funcs := [Det.fn, fn], exports := [⟨"skip", 1⟩]}
  let im ← checked m
  unless (routed m im 1 fn).isSome do
    throw (IO.userError "missing checked block guard")
  let starts ← IO.ofExcept (boundaries im.code)
  let mut jumps := 0
  let mut calls := 0
  for i in [im.entries[1]!:im.code.size] do
    unless starts[i]! do continue
    if im.code[i]! == 0xe8 then calls := calls+1
    if im.code[i]! == 0xe9 && jumps < 2 then
      jumps := jumps+1
      if (flipCodeBit im (i+1)).checkExecution m then
        throw (IO.userError "damaged conditional block exit accepted")
  unless jumps == 2 && calls == 2 do throw (IO.userError "missing conditional calls")
  let nested := Region.guarded [.localGet 0, .localGet 1] (.plain [.constI64 5, .localSet 2])
    (.binary .slt)
  let leaf := {Det.fn with body := nested.program ++ [.localGet 2]}
  discard <| checked {Det.source with funcs := [leaf]}

-- The result is a callee's return above three older operands. Check the
-- copy at the exit as well as the jump immediately after that copy.
private def carryCases : IO Unit := do
  let values : Wasm.Program := [.constI64 11, .localGet 0, .localGet 1, .localGet 0,
    .localGet 1, .localGet 2, .localGet 3, .call 0]
  for transfer in [Wasm.Instruction.ret, .br 0, .br 1] do
    let inner := values ++ [transfer, .unreachable]
    let fn := {Det.fn with body := [.block 0 1 inner [] [.i64]]}
    let m := {Det.source with funcs := [Det.fn, fn], exports := [⟨"carry", 1⟩]}
    let im ← checked m
    unless (routed m im 1 fn).isSome do
      throw (IO.userError "missing checked result transfer")
    let move := im.code.size-60-5-16
    let expected := Slot.pushLocal 7 4
    unless (im.code.extract move (move+16)).data.toList == expected do
      throw (IO.userError "expected result move from slot 7 to slot 4")
    for i in [move+4, move+12, move+17] do
      if (flipCodeBit im i).checkExecution m then
        throw (IO.userError "changed result source, destination or target accepted")

private def repeatCases : IO Unit := do
  let test : Wasm.Program := [.localGet 0, .constI64 0]
  let loop := Region.repeatWhile (.plain LoopCall.update) test (.binary .ne)
  let guarded := Region.guarded [.localGet 1] (.plain LoopCall.update) .zero
  let guardedLoop := Region.repeatWhile guarded test (.binary .ne)
  for reg in [loop, .scope loop, guardedLoop] do
    let fn := {LoopCall.fn with body := reg.program ++ MulLoop.suffix}
    let m := {LoopCall.source with funcs := [Madd.fn, fn]}
    let im ← checked m
    unless (routed m im 1 fn).isSome do
      throw (IO.userError "bottom-tested loop not checked")
    let starts ← IO.ofExcept (boundaries im.code)
    let mut back := 0
    for i in [im.entries[1]!:im.code.size] do
      if starts[i]! && im.code[i]! == 0xe9 && im.code[i+4]! >= 0x80 then
        back := back+1
        if (flipCodeBit im (i+1)).checkExecution m then
          throw (IO.userError "changed back edge accepted")
    unless back == 1 do throw (IO.userError "missing bottom-of-loop back edge")
  let leaf := Region.repeatWhile (.plain MulLoop.update) test (.binary .ne)
  let plain := {MulLoop.fn with body := leaf.program ++ MulLoop.suffix}
  discard <| checked {MulLoop.source with funcs := [plain]}

-- A value-producing join supplies an argument of a real native CALL.
-- The return arm must skip the suffix, but a local break must enter it.
private def resumeCases : IO Unit := do
  let suffix : Wasm.Program := [.localGet 1, .localGet 2, .localGet 3, .call 0,
    .constI64 7, .addI64]
  let join := fun x => choice [.localGet 0] x [.localGet 2] .zero [.i64]
  for op in [Wasm.Instruction.ret, .br 0, .br 1] do
    let arm : Wasm.Program := [.constI64 5, op]
    let inner := join arm
    let nested : Wasm.Program := [.block 0 1 (inner ++ [.constI64 3, .mulI64]) [] [.i64]]
    for p in [inner, nested] do
      let fn := {Det.fn with body := p ++ suffix}
      moving {Det.source with funcs := [Det.fn, fn], exports := [⟨"resume", 1⟩]} 1

-- Widen a comparison to an ordinary word. Keep another word live
-- underneath it and use the result as an argument of a native call.
private def widenedCases : IO Unit := do
  let mix := {Det.fn with body := [.localGet 3, .localGet 0, .wrapI64, .extendUI32,
    .const 4294967295, .extendUI32, .localGet 1, .call 0]}
  moving {Det.source with funcs := [Det.fn, mix], exports := [⟨"mix", 1⟩]} 1
  for pred in [Condition.zero, .binary .eq, .binary .ne, .binary .ult,
      .binary .ule, .binary .uge, .binary .slt, .binary .sle] do
    let g : Wasm.Program := match pred with
      | .zero => [.localGet 0]
      | .binary _ => [.localGet 0, .localGet 1]
    let expr := g ++ [pred.op, .extendUI32]
    let plain := {Det.fn with body := [.localGet 2] ++ expr ++ [.addI64]}
    let m := {Det.source with funcs := [plain]}
    let im ← checked m
    let starts ← IO.ofExcept (boundaries im.code)
    let mut found := false
    for i in [0:im.code.size-20] do
      if starts[i]! && im.code[i]! == 0x0f && im.code[i+1]! &&& 0xf0 == 0x90 then
        found := true
        if (flipCodeBit im (i+1)).checkExecution m then
          throw (IO.userError "wrong comparison accepted in a widened word")
        -- SETcc, MOVZX, store, then the extension load's displacement.
        if (flipCodeBit im (i+18)).checkExecution m then
          throw (IO.userError "wrong slot accepted in an extension")
    unless found do throw (IO.userError "missing word comparison")
    let fn := {Det.fn with body := [.localGet 2] ++ expr ++ [.localGet 1, .localGet 3, .call 0]}
    moving {Det.source with funcs := [Det.fn, fn], exports := [⟨"cmp", 1⟩]} 1

private def typedIntervals : IO Unit := do
  let add : Wasm.Program := [.wrapI64, .extend8S, .const 1, .add, .extendUI32]
  let mask : Wasm.Program := [.wrapI64, .const 255, .and, .extendUI32]
  -- The first operand survives the typed interval and the real call.
  let data := [Wasm.Instruction.localGet 0, .localGet 1] ++ add ++
    [.localGet 1, .localGet 2, .localGet 3, .call 0] ++ mask ++ [.addI64]
  let caller := {Det.fn with body := data}
  let m := {Det.source with funcs := [Det.fn, caller], exports := [⟨"combine", 1⟩]}
  moving m 1
  let tick := [Wasm.Instruction.localGet 1] ++ add ++ [.constI64 1, .localGet 2, .call 0] ++
    mask ++ [.localSet 2, .localGet 0, .constI64 1, .subI64, .localSet 0]
  let loop := {LoopCall.fn with
    body := (Region.loop MulLoop.guardCode tick).program ++ MulLoop.suffix}
  let mixed := {LoopCall.source with funcs := [Madd.fn, loop]}
  moving mixed 1
  let im ← checked mixed
  let starts ← IO.ofExcept (boundaries im.code)
  let mut operators := 0
  for i in [im.entries[1]!:im.code.size-1] do
    if starts[i]! && (im.code[i]! == 1 || im.code[i]! == 0x21) && im.code[i+1]! == 0xc8 then
      operators := operators + 1
      if (flipCodeBit im i).checkExecution mixed then
        throw (IO.userError "damaged arithmetic accepted inside loop")
  unless operators == 2 do throw (IO.userError "missing arithmetic around call")
  let self := [Wasm.Instruction.localGet 1] ++ add ++ [.localGet 0, .constI64 1,
    .subI64, .localGet 1, .localGet 2, .call 0] ++ mask ++ [.addI64, .localSet 2]
  let recursiveFn := {RecAdd.fn with body := choice MulLoop.guardCode [] self ++ MulLoop.suffix}
  let recModule := {RecAdd.source with funcs := [recursiveFn]}
  let recursiveImage ← checked recModule
  unless allBodies recModule recursiveImage do
    throw (IO.userError "missing recursive proof for typed intervals")

private def scalarCase (ps : List Wasm.ValueType) (r : Wasm.ValueType)
    (body : Wasm.Program) (locals : List Wasm.ValueType := []) : Wasm.Module :=
  let fn := {Madd.fn with params := ps, results := [r], body, locals}
  let ty := Wasm.FuncType.mk ps [r]
  {funcs := [fn], types := [ty], gcTypes := [{comp := .func ty}], exports := [⟨"typed", 0⟩]}

private def typedCalls : IO Unit := do
  let outer := {Madd.fn with params := [.i64], body := [.localGet 0, .call 1]}
  let middle := {outer with body := [.localGet 0, .wrapI64, .localGet 0, .call 2, .extendUI32]}
  let leaf := {Madd.fn with
    params := [.i32, .i64], results := [.i32], typeIdx := some 1,
    body := [.localGet 0, .localGet 1, .wrapI64, .add]}
  let types := [Wasm.FuncType.mk outer.params outer.results, Wasm.FuncType.mk leaf.params leaf.results]
  let m : Wasm.Module := {
    funcs := [outer, middle, leaf], types,
    gcTypes := types.map fun t => {comp := .func t}, exports := [⟨"twice", 0⟩]}
  let im ← checked m
  unless Typed.useScalar m outer && Typed.linkedCalls m im 0 outer do
    throw (IO.userError "forward mixed call chain not recovered")
  let twice := {leaf with locals := [.i32], body := [.localGet 0, .localTee 2,
    .localGet 2, .localGet 1, .call 2, .localGet 1, .call 2, .add]}
  let next := {m with funcs := [outer, middle, leaf, twice]}
  let im ← checked next
  -- Call in the guard, call in the update, and a word preserved across
  -- the zero-iteration exit as well as the restart.
  let guarded := {leaf with body := [.localGet 1, .block 0 0 [.loop 0 0
    [.localGet 0, .constI64 0, .call 2, .eqz, .br_if 1,
     .localGet 0, .constI64 4294967295, .call 2, .localSet 0, .br 0] [] []] [] [], .wrapI64]}
  let pretested := {m with funcs := [outer, middle, leaf, guarded]}
  let preImage ← checked pretested
  let start := preImage.entries[3]! + 38+30+16
  let test := start+18+18+24+25
  let back := test+21+18+18+24+16
  for ip in [test+16, back] do
    unless preImage.code[ip]! == 0xe9 do throw (IO.userError "expected mixed loop edge")
    if (flipCodeBit preImage (ip+1)).checkExecution pretested then
      throw (IO.userError "damaged pre-test loop displacement accepted")
  -- An i64 operand stays below the label. Each iteration calls a mixed
  -- signature, stores the narrow result and tests it before restarting.
  let countdown := {leaf with body := [.localGet 1, .loop 0 0
    [.localGet 0, .constI64 4294967295, .call 2, .localTee 0, .br_if 0] [] [], .wrapI64]}
  let repeatCase := {m with funcs := [outer, middle, leaf, countdown]}
  let repeatImage ← checked repeatCase
  let condition := repeatImage.entries[3]! + 38+30+16+18+18+24+16
  unless repeatImage.code[condition+16]! == 0xe9 do
    throw (IO.userError "expected mixed loop back edge")
  for place in [condition+12, condition+17] do
    if (flipCodeBit repeatImage place).checkExecution repeatCase then
      throw (IO.userError "corrupted mixed loop destination accepted")
  let arm := Wasm.Instruction.iff 0 1
    [.const 0, .localGet 1, .call 2] [.localGet 2, .localGet 1, .call 2] [] [.i32]
  let choice := {leaf with
    typeIdx := some 2, params := [.i32, .i64, .i32],
    body := [.localGet 2, .block 0 1 [.localGet 0, arm] [] [.i32], .add]}
  let types := types ++ [Wasm.FuncType.mk choice.params choice.results]
  let branches := {m with
    funcs := [outer, middle, leaf, choice], types, gcTypes := types.map fun t => {comp := .func t}}
  let actual ← checked branches
  let gate := actual.entries[3]! + 38+3*15+18+18
  let yes := gate+16+18+16
  let no := yes+24+5+18+16
  for site in [yes, no] do
    unless actual.code[site+11]! == 0xe8 do throw (IO.userError "expected CALL in conditional")
    if (flipCodeBit actual (site+12)).checkExecution branches then
      throw (IO.userError "wrong mixed call destination in conditional accepted")
  let first := im.entries[3]! + 38 + 30 + 18 + 18 + 16 + 18 + 16
  for atByte in [first+12, first+24+16+12] do
    if (flipCodeBit im atByte).checkExecution next then
      throw (IO.userError "corrupted mixed call accepted")
  let cycle := {m with funcs := [outer, middle, {leaf with body := [.localGet 0, .localGet 1, .call 2]}]}
  let (_, recursive) ← IO.ofExcept (fromWasm (← IO.ofExcept (Wasm.Encoding.encode cycle)))
  if Typed.linkedCalls cycle recursive 0 outer then
    throw (IO.userError "cycle discharged its own typed call obligation")
  -- Decrement an i32, keep an i64 seed, add one after the call.
  -- Exercise a self edge and both directions of a mutually recursive pair.
  let count (target : Nat) := {leaf with body := [.localGet 0, .eqz, .iff 0 1
    [.localGet 1, .wrapI64]
    [.localGet 0, .const 4294967295, .add, .localGet 1, .call target, .const 1, .add] [] [.i32]]}
  for group in [[count 2], [count 3, count 2]] do
    let calls := {m with funcs := [outer, middle] ++ group}
    let image ← checked calls
    unless Typed.needsDepth calls outer && Typed.recursiveCheck calls image 0 outer do
      throw (IO.userError "mixed recursive path failed to propagate through wrapper")
    let starts ← IO.ofExcept (boundaries image.code)
    let mut seen := 0
    for i in [image.entries[2]!:image.code.size] do
      if starts[i]! && image.code[i]! == 0xe8 then
        seen := seen + 1
        if (flipCodeBit image (i+1)).checkExecution calls then
          throw (IO.userError "bad recursive displacement accepted")
    unless seen == group.length do throw (IO.userError "missing mixed recursive call")
  -- Acyclic wrappers can call a looping child via the same fuel-indexed proof.
  discard <| checked {m with funcs := [outer, {middle with
    body := [.localGet 0, .wrapI64, .localGet 0, .call 3, .extendUI32]}, leaf, guarded]}
  -- The inner block has an i32 below it. The taken transfer must
  -- overwrite that slot and the untaken one must leave it intact.
  let get := [Wasm.Instruction.localGet 0, .localGet 1, .call 2]
  for suffix in [[Wasm.Instruction.br 1, .unreachable], [.br 2, .unreachable],
      [.ret, .unreachable], [.localGet 0, .br_if 1, .localSet 0]] do
    let exits := {leaf with body := [.block 0 1 [.const 73,
      .block 0 0 (get ++ suffix) [] []] [] [.i32]]}
    let escapes := {m with funcs := [outer, middle, leaf, exits]}
    let image ← checked escapes
    let starts ← IO.ofExcept (boundaries image.code)
    let (_, body) := Link.Dynamic.recover image.code image.entries 3 2
    let first := image.entries[3]! + 38+30
    let mut changed := 0
    for i in [first:first+body.length] do
      if starts[i]! && image.code[i]! == 0xe9 then
        changed := changed + 1
        for byte in [i-4, i+1] do
          if (flipCodeBit image byte).checkExecution escapes then
            throw (IO.userError "damaged carried slot or destination accepted")
    unless changed == 1 do throw (IO.userError "missing mixed outward jump")
  -- Restart from inside an if. Exit the loop with a result on the
  -- other arm. Preserve an older operand across the call and restart.
  let restartArm := Wasm.Instruction.iff 0 1
    [.localGet 0, .constI64 4294967295, .call 2, .localSet 0, .br 1]
    [.localGet 1, .wrapI64] [] [.i32]
  let restart := {leaf with body := [.const 5, .loop 0 1 [.localGet 0, restartArm] [] [.i32], .add]}
  discard <| checked {m with funcs := [outer, middle, leaf, restart]}
  let args := {leaf with typeIdx := some 1, body :=
    [.localGet 0, .extendUI32, .localGet 1, .localGet 1, .call 0, .wrapI64]}
  let types := [Wasm.FuncType.mk Madd.fn.params Madd.fn.results, Wasm.FuncType.mk args.params args.results]
  discard <| checked {
    funcs := [Madd.fn, args], types,
    gcTypes := types.map fun t => {comp := .func t}, exports := [⟨"mixedMadd", 1⟩]}

private def typedCases : IO Unit := do
  typedCalls
  let a32 := scalarCase [.f32] .i32 [.localGet 0, .f32Abs, .i32ReinterpretF32]
  let a64 := scalarCase [.f64] .i64 [.localGet 0, .f64Abs, .i64ReinterpretF64]
  for (m, pos) in [(a32, 38+15+18+8+1), (a64, 38+15+16+8+4)] do
    let binary ← checked m
    if (flipCodeBit binary pos).checkExecution m then
      throw (IO.userError "changed absolute-value mask or bit index accepted")
  discard <| checked (scalarCase [.i32] .i32
    [.localGet 0, .f32ReinterpretI32, .f32Abs, .i32ReinterpretF32])
  discard <| checked (scalarCase [.i64] .i64
    [.localGet 0, .f64ReinterpretI64, .f64Abs, .i64ReinterpretF64])
  discard <| checked (scalarCase [.i64] .i64
    [.localGet 0, .eqzI64, .iff 0 1
      [.const 1, .const 2, .add, .extendUI32]
      [.localGet 0, .f64ReinterpretI64, .f64Abs, .i64ReinterpretF64] [] [.i64]])
  let ps : List Wasm.ValueType := [.i32, .i64, .f32, .f64]
  let arm := Wasm.Instruction.iff 0 1 [.localGet 1] [.localGet 2] [] [.i32]
  let mx := scalarCase [.i32, .i32, .i32] .i32
    [.localGet 0, .localGet 1, .localGet 2, .gtU, arm, .add]
  let compiled ← checked mx
  -- Leave one i32 below the arms. A damaged else or join must fail.
  let off := 38+3*15+3*18+33
  for pos in [off+12, off+16+18+1] do
    if (flipCodeBit compiled pos).checkExecution mx then
      throw (IO.userError "damaged typed conditional accepted")
  let body : Wasm.Program := [.localGet 0, .iff 0 1
    [.localGet 1, .localTee 3] [.localGet 2, .localTee 3] [] [.i32]]
  discard <| checked (scalarCase [.i32, .i32, .i32] .i32
    [.block 0 1 [.loop 0 1 body [] [.i32]] [] [.i32], .localGet 3, .and] [.i32])
  discard <| checked (scalarCase [.i32, .f64, .f64] .f64
    [.localGet 0, .iff 0 1 [.localGet 1] [.localGet 2] [] [.f64]])
  for (t, i) in ps.zipIdx do
    let z := scalarCase [] t [.localGet i] ps
    let generated ← checked z
    if (flipCodeBit generated (38+18*i+2)).checkExecution z then
      throw (IO.userError "wrong local initializer accepted")
    let store := scalarCase ps t [.localGet i, .localSet (4+i), .localGet (4+i)] ps
    discard <| checked store
  discard <| checked (scalarCase [.i64] .i64
    [.localGet 0, .wrapI64, .localTee 1, .localGet 1, .add, .extendUI32] [.i32])
  discard <| checked (scalarCase [.i32] .i32 [.localGet 63, .localGet 0, .add]
    (List.replicate 63 .i32))
  for (t, i) in ps.zipIdx do
    let m := scalarCase ps t [.localGet i, .localTee i, .drop, .localGet i]
    let im ← checked m
    unless (Typed.inspect m im 0 m.funcs[0]!).isSome do
      throw (IO.userError "typed argument rejected")
    -- The first read follows the four fixed argument copies.
    if (flipCodeBit im (38+15*4+4)).checkExecution m then
      throw (IO.userError "wrong scalar input displacement accepted")
    if Typed.short t && (flipCodeBit im (38+15*4+9)).checkExecution m then
      throw (IO.userError "wrong narrow register move accepted")
  for (t, op) in [(Wasm.ValueType.i32, Wasm.Instruction.const 4294967295),
      (.f32, .f32Const 0x7fc00001), (.f64, .f64Const 0x8000000000000000)] do
    discard <| checked (scalarCase [] t [op])
  for op in [Wasm.Instruction.add, .and, .eq, .ltU, .gtU, .leU, .geU] do
    let m := scalarCase [.i32, .i32] .i32 [.localGet 0, .localGet 1, op]
    let im ← checked m
    -- Two incoming copies, two narrowing reads, and two operand loads.
    let pc := 38 + 15*2 + 18*2 + 16
    if (flipCodeBit im pc).checkExecution m then
      throw (IO.userError "wrong i32 binary operator accepted")
    let cmp := match op with | .add | .and => false | _ => true
    if cmp &&
        (flipCodeBit im (pc+3+1)).checkExecution m then
      throw (IO.userError "wrong i32 comparison condition accepted")
  for op in [Wasm.Instruction.eqz, .extend8S] do
    let m := scalarCase [.i32] .i32 [.localGet 0, op]
    let im ← checked m
    if (flipCodeBit im (38+15+18+8+1)).checkExecution m then
      throw (IO.userError "wrong i32 unary operator accepted")
  discard <| checked (scalarCase [.i64] .i64
    [.localGet 0, .wrapI64, .extend8S, .const 1, .add, .extendUI32])
  discard <| checked (scalarCase [.i32, .i64] .i32
    [.localGet 0, .extendUI32, .localGet 1, .addI64, .wrapI64])
  discard <| checked (scalarCase ps .i32 [.localGet 1, .eqzI64])
  discard <| checked (scalarCase ps .i32
    [.localGet 1, .constI64 17, .shrSI64, .localGet 1, .ltSI64, .localSet 0, .localGet 0])

def main : IO Unit := do
  typedIntervals
  typedCases
  widenedCases
  resumeCases
  repeatCases
  carryCases
  guardedCases
  labelCases
  localCases
  zeroArity
  exitCases
  shiftCases
  returnCases
  guardCases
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
