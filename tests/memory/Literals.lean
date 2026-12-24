import Verified.Examples.Literals
import Verified.Memory.Correct

open Wasm Verified.Memory

namespace LiteralTests

private def source := Verified.Examples.Literals.compiled.module

private def entry := 6

#guard source.exports.any (fun e => e.name == "lookup" && e.funcIdx == entry)

private def accepted (m : Module) (name : String) : Bool :=
  match m.exports.find? (fun e => e.name == name) with
  | some e => (plan m e.funcIdx).isOk
  | none => false

#guard accepted source "lookup"
#guard ((lookupPass entry).run source).isOk
#guard !((lookupPass 0).run source).isOk
#guard !accepted source "constant"
#guard !accepted source "repeated"
#guard !accepted source "helper"
#guard !accepted source "loop"
#guard !accepted source "alloc"
#guard !accepted source "release"
#guard !accepted { source with types := [] } "lookup"
#guard !accepted { source with startFunc := some entry } "lookup"
#guard !accepted { source with memory := none } "lookup"
#guard !accepted { source with globals := [] } "lookup"
#guard !accepted { source with funcs := source.funcs.set 0 (LeanExe.Runtime.releaseFunction 0) }
  "lookup"

/-- The eligible literal starts inside the segment. A fabricated length that
runs off the end must fail even when the entire function matches the template. -/
private def sample (base : Nat) (bytes : Verified.Bytes.Literal) : Module :=
  { source with funcs := source.funcs.set entry (original entry base bytes) }

#guard (plan (sample 4099 [128, 1]) entry).isOk
#guard !(plan (sample 4095 [1]) entry).isOk
#guard !(plan (sample 4101 [1, 2]) entry).isOk
#guard !(plan (sample 4096 []) entry).isOk

private def changed : Wasm.Function :=
  let f := original entry 4096 [65, 0, 255]
  { f with body := f.body ++ [.nop] }

#guard !(plan { source with funcs := source.funcs.set entry changed } entry).isOk
#guard !(plan source source.funcs.length).isOk

private def once : Bool :=
  match plan (sample 4099 [128, 1]) entry with
  | .error _ => false
  | .ok p => p.base == 4099 && p.bytes == [128, 1] &&
      !(plan p.output entry).isOk && p.output.funcs.length == source.funcs.length

#guard once

#print axioms Verified.Memory.eq_of_instrs
#print axioms Verified.Memory.wp_directGet
#print axioms Verified.Memory.wp_literalGet
#print axioms Verified.Memory.Plan.wp_body
#print axioms Verified.Memory.Plan.function
#print axioms Verified.Memory.Plan.other
#print axioms Verified.Memory.Plan.outputRuntime
#print axioms Verified.Memory.Plan.runs
#print axioms Verified.Memory.Plan.implementsStatic
#print axioms Verified.Memory.Plan.encodedRuns
#print axioms Verified.Memory.optimize_runs

end LiteralTests
