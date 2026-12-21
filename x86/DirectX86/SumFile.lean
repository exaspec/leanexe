import Demos.RunningSum.Correct
import DirectX86.CommandStart
import DirectX86.SumImage
import LeanExe.Pipeline.FileBytes

-- Point file_theorems at the existing encoding lemmas so the kernel
-- compares the file in parts without re-evaluating the whole encoder.
abbrev Demos.RunningSum.command.module := Demos.RunningSum.module

namespace LeanExe.X86.SumFile
open LeanExe.X86.Link

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

file_theorems input Demos.RunningSum.command "../../build/x86/commands/sum.wasm" from Demos.RunningSum.integer_bytes

open Wasm Verified Verified.Wasi LeanExe.Wasi LeanExe.Pipeline LeanExe.Runtime
open Demos.RunningSum
open Demos.StreamFold (StreamPosition StreamHost stdoutWords)

/-- Total correctness for the command file passed to the x86 compiler.
The output list and exit status are for the full stream, including the
prefix before the first malformed line. This is a Talos execution claim. -/
theorem wasm_stdout {World : Type} (host : Host World)
    (targetHost : HostEnv (Observed World)) (world : Observed World)
    (rep : StreamPosition → World → Prop) (streams : StreamHost host rep)
    {position : StreamPosition} (represented : rep position world.world)
    (events : world.events = []) (empty : position.output = [])
    (bounds : InputBounds position.input) {L D : Nat} (limits : InputLimits L D position.input)
    (valid : targetHost.Satisfies Demos.RunningSum.module (hostSpec host))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535) (accepted : ExitAccepted host rep) :
    ∃ m values status,
      Encoding.decode (binary_file% "../../build/x86/commands/sum.wasm") = .ok m ∧
      InputValues position.input values status ∧
      ∃ bound, ∀ fuel ≥ bound, ∃ final,
        run fuel m startIndex (initialStore world) [] targetHost = .Trap final exitTrap ∧
          stdoutWords final.host.events = cumulativeOutput values ∧
          host.exited final.host.world = some status := by
  obtain ⟨values, status, input, result⟩ := initial_terminates_integer host targetHost world rep
    streams represented events empty bounds limits valid room accepted
  exact ⟨_, values, status, input_file_decode, input, result⟩

#print axioms wasm_stdout

def executable : Disk :=
  ⟨file_nat% "build/x86/commands/sum", file_size% "build/x86/commands/sum"⟩

theorem linked : Preserved objectFile executable .code ∧ Preserved objectFile executable .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable :=
  artifacts input_file_decode linked (by decide +kernel)

#print axioms files

theorem exact_object : Native.Object.compileObject
    (binary_file% "../../build/x86/commands/sum.wasm") = .ok objectFile.contents :=
  (files.compile_iff (by decide +kernel)).mpr ⟨image_entries, image_entries_eq, image⟩

#print axioms exact_object

theorem wired : Command.Wired Demos.RunningSum.module objectFile executable
    startIndex :=
  Command.wired rfl rfl (by decide +kernel)

#print axioms wired

theorem guest : Command.Guest Demos.RunningSum.module objectFile executable
    startIndex :=
  ⟨Native.Object.Info.linked files (by decide +kernel) Demos.RunningSum.command.validity exact_object,
    wired, by decide +kernel⟩

#print axioms guest

theorem stack {src : ByteArray} {e : Disk} (a : Artifacts src Demos.RunningSum.module objectFile e) :
    Execution.Depth.Limit Demos.RunningSum.module (linkedImage objectFile e)
      startIndex 12560 := by
  rw [a.linkedImage_eq image_entries_eq]
  apply Execution.Depth.limit_of_check (d := 128)
  simp only [Execution.Depth.checkLimit, Execution.charge, Disk.text_word]
  decide +kernel

#print axioms stack

theorem guest_stdout {World : Type} (host : Host World)
    {h : Execution.Host (Observed World)} (world : Observed World)
    (rep : StreamPosition → World → Prop) (streams : StreamHost host rep)
    {position : StreamPosition} (represented : rep position world.world)
    (events : world.events = []) (empty : position.output = [])
    (bounds : InputBounds position.input) {L D : Nat} (limits : InputLimits L D position.input)
    (valid : h.env.Satisfies Demos.RunningSum.module (hostSpec host))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535) (accepted : ExitAccepted host rep)
    {X : _root_.X86.Demo.Setting} {s : Execution.Site} {x : Execution.Machine}
    (call : Command.Invocation Demos.RunningSum.module objectFile executable 12560 X s h world x) :
    ∃ values status final, InputValues position.input values status ∧
      Command.Trapped Demos.RunningSum.module objectFile executable startIndex 12560
        X s h world x final (.host exitTrap) (h.failure exitTrap) ∧
      stdoutWords final.host.events = cumulativeOutput values ∧
      host.exited final.host.world = some status := by
  obtain ⟨values,status,input,fuel,result⟩ := initial_terminates_integer host h.env world rep
    streams represented events empty bounds limits valid room accepted
  obtain ⟨final,run,out,code⟩ := result fuel (Nat.le_refl _)
  exact ⟨values,status,final,input,guest.exit (stack files) call run,out,code⟩

#print axioms guest_stdout

theorem dispatch : Command.Dispatches objectFile executable startIndex :=
  wired.dispatch

#print axioms dispatch

end LeanExe.X86.SumFile
