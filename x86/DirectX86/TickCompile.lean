module

public import DirectX86.Tick
public import DirectX86.InfoLinked
public import DirectX86.CompileStages
public import Verified.Wasi.ReflectValidity
meta import Verified.Wasi.ReflectValidity
meta import DirectX86.Tick
import all Init.Data.Range.Basic
import all Init.Data.Array.Basic

@[expose] public section

namespace LeanExe.X86.Tick
open Wasm Wasm.SmallStep Execution

open Native

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

run_cmd Verified.Wasi.Reflect.emitValidity `ticks ``sample

theorem integer : Sim.Syntax.Checked sample Sim.integerOnly := by
  apply Sim.Syntax.checked (d := 8)
  decide +kernel

private def facts : Option (Nat × Nat × Bool) := do
  let im ← (Native.compile sample).toOption
  let info ← (Object.describe sample im).toOption
  return (charge sample im 1, charge sample im 2, decide (im.code.size < 256^8 ∧ info.size < 256^8))

private theorem sizes : facts = some (32, 32, true) := by decide +kernel

theorem compiled :
    ∃ (im : Native.Image) (info : ByteArray) (c : Object.Info.Contents),
      Object.compileObject wasm = .ok (Object.elf im.code info) ∧
      Native.compile sample = .ok im ∧ Object.describe sample im = .ok info ∧
      ((Object.elf im.code info).data.toList.drop 64).take im.code.size = im.code.data.toList ∧
      Object.Info.read.run info.data.toList = .ok (c, []) ∧ Object.Info.Program sample im c ∧
      charge sample im 1 = 32 ∧ charge sample im 2 = 32 := by
  have eq := sizes
  unfold facts at eq
  obtain ⟨im, first, eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨info, second, eq⟩ := Option.bind_eq_some_iff.mp eq
  have code := Native.succeeded first
  have desc := Native.succeeded second
  have sizes' := Option.some.inj eq
  simp only [Prod.mk.injEq, decide_eq_true_eq] at sizes'
  obtain ⟨one, two, small, len⟩ := sizes'
  have parsed : fromWasm wasm = .ok (sample, im) := by
    unfold fromWasm
    rw [decoded]
    change (do return (sample, ← Native.compile sample)) = _
    rw [code]
    rfl
  have file : Object.compileObject wasm = .ok (Object.elf im.code info) := by
    unfold Object.compileObject
    rw [parsed]
    change (do return Object.elf im.code (← Object.describe sample im)) = _
    rw [desc]
    rfl
  obtain ⟨j, _, gen, _, _, text, body⟩ := Sim.compiled_integer ticks.validity decoded file integer
  cases Except.ok.inj (gen.symm.trans code)
  obtain ⟨c, read, describes, fits⟩ := Object.Info.read_describe ticks.validity code desc small len
  exact ⟨_, _, c, file, code, desc, text, read, ⟨ticks.validity, describes, fits, body⟩, one, two⟩

#print axioms ticks.validity
#print axioms compiled

end LeanExe.X86.Tick
