import DirectX86.ObjectProof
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

private theorem rejected {m : Module} (h : scalarModule m = false) (d : Nat) (image : Image) :
    compile m d ≠ .ok image := by
  intro compiled
  exact Bool.false_ne_true (h.symm.trans (compile_scalar compiled))

theorem unusedVectorLocal (d : Nat) (image : Image) :
    compile { funcs := [{ locals := [.v128], results := [.i32], body := [.const 42] }] } d ≠
      .ok image :=
  rejected (by decide +kernel) d image

theorem unreachableVectorLoad (d : Nat) (image : Image) :
    compile {
      memory := some { pagesMin := 1 }
      funcs := [{
        results := [.i32]
        body := [.unreachable, .block 0 0 [.const 0, .v128Load 0, .drop], .const 42]
      }]
    } d ≠ .ok image :=
  rejected (by decide +kernel) d image

theorem unusedVectorSignature (d : Nat) (image : Image) :
    compile { funcs := [], types := [{ params := [.v128] }] } d ≠ .ok image :=
  rejected (by decide +kernel) d image

theorem vectorLabel (d : Nat) (image : Image) :
    compile { funcs := [{ body := [.block 0 1 [.unreachable] [] [.v128], .drop] }] } d ≠
      .ok image :=
  rejected (by decide +kernel) d image

#print axioms unusedVectorLocal
#print axioms unreachableVectorLoad
#print axioms unusedVectorSignature
#print axioms vectorLabel

#eval IO.ofExcept scalarChecks

end LeanExe.X86.Native.Check
