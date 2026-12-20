import DirectX86.Verified
import DirectX86.MutableSum
import DirectX86.DetPlus
import LeanExe.Encoding

/-! Exercise the compiled analyzer, including a long accepted prefix and
failure after that prefix. The file proofs separately check kernel reduction. -/

open LeanExe.X86 LeanExe.X86.Native LeanExe.X86.Slot

private def checkArity (k : Nat) : IO Unit := do
  let f := { MutableSum.fn with params := List.replicate k .i64 }
  let ty := Wasm.FuncType.mk f.params f.results
  let m := { MutableSum.source with funcs := [f], types := [ty], gcTypes := [{ comp := .func ty }] }
  let src ← IO.ofExcept (Wasm.Encoding.encode m)
  let obj ← IO.ofExcept (Object.compileObject src)
  match Object.compileVerified src with
  | .ok checked =>
    unless k ≤ 64 && checked == obj do throw (IO.userError s!"unexpected verified object for {k} arguments")
  | .error msg =>
    if k ≤ 64 then throw (IO.userError msg)

def main : IO Unit := do
  -- The fixed-slot frame now extends to 64 words for homogeneous i64
  -- signatures. Retain the old boundary and check both sides of the new one.
  for k in [8, 9, 63, 64, 65] do checkArity k
  let padding := List.replicate 50000 Wasm.Instruction.nop
  let fn := { MutableSum.fn with body := padding ++ MutableSum.fn.body }
  let m := { MutableSum.source with funcs := [fn, MutableSum.fn] }
  let wasm ← IO.ofExcept (Wasm.Encoding.encode m)
  let plain ← IO.ofExcept (Object.compileObject wasm)
  let verified ← IO.ofExcept (Object.compileVerified wasm)
  unless plain == verified do throw (IO.userError "different object for long body")
  let (_, im) ← IO.ofExcept (fromWasm wasm)
  let some a := Linear.validate fn (im.slotsAt 0) | throw (IO.userError "long body rejected")
  unless a.steps == 12 && a.peak == 4 && a.height == 1 do
    throw (IO.userError "wrong stack effect")
  let some off := im.entries[1]? | throw (IO.userError "missing second function")
  let n := im.slotsAt 1
  let accepts := fun text => Link.checkFlow text im.entries 1 2 n a.code
  unless accepts im.code do throw (IO.userError "second body rejected")
  let pos := off + 38 + (argumentsBytes 2).length
  if accepts (im.code.set! pos (im.code[pos]! ^^^ 1)) then
    throw (IO.userError "accepted a changed instruction")
  if accepts (im.code.extract 0 (im.code.size - 1)) then
    throw (IO.userError "accepted a truncated function")
  let invalid : List Wasm.Program :=
    [[.drop], [.localGet 2], [.localGet 0, .localGet 1], [.const 1]]
  for suffix in invalid do
    if (Linear.validate {fn with body := padding ++ suffix} n).isSome then
      throw (IO.userError "accepted invalid stack, local index or result type")
  let privateCall := { DetPlus.source with exports := Det.source.exports }
  let src ← IO.ofExcept (Wasm.Encoding.encode privateCall)
  let _ ← IO.ofExcept (Object.compileObject src)
  if (Object.compileVerified src).toOption.isSome then
    throw (IO.userError "accepted an unverified private function")
  IO.println "verified calls: arities, long body, byte changes, truncation, invalid effects and private calls passed"
