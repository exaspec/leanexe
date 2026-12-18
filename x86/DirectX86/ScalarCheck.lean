import DirectX86.DecodeNative
import DirectX86.Floating

open Wasm

namespace LeanExe.X86.Native.Check

def checkScalar (i : Instruction) : Except String Unit := do
  let some op := (integer 0 i).orElse (fun _ => floating i)
    | throw s!"missing scalar lowering for {repr i}"
  let (_, b) ← (do
    op.emit
    mark 0
    raw [0xc3] : Build Unit).run { labels := #[none] }
  try
    let _ ← checkedLink b
  catch e => throw s!"{repr i}: {e}"

def scalarChecks : Except String Unit := do
  for code in [:256] do
    match Encoding.Decoder.plain code.toUInt8 with
    | some .nop | some .unreachable | some .drop | some .ret | none => pure ()
    | some i => checkScalar i
  for i in [Instruction.i32TruncSatF32S, .i64TruncSatF32U, .i64TruncSatF64U] do
    checkScalar i

#eval IO.ofExcept scalarChecks

end LeanExe.X86.Native.Check
