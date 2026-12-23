import Demos.RunningSumFp.Correct
import DirectX86.CommandStart
import DirectX86.SumFpImage
import LeanExe.Pipeline.FileBytes

-- Point file_theorems at the existing encoding lemmas so the kernel
-- compares the file in parts without re-evaluating the whole encoder.
abbrev Demos.RunningSumFp.command.module := Demos.RunningSumFp.module

namespace LeanExe.X86.SumFpFile
open LeanExe.X86.Link

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

file_theorems input Demos.RunningSumFp.command "../../build/x86/commands/sumfp.wasm" from Demos.RunningSumFp.bytes

open Wasm Verified Verified.Wasi LeanExe.Wasi Demos.RunningSumFp

/-- Transfer the process refinement, including ordered host effects, to
the file given to the compiler. Talos fuel exhaustion is excluded. -/
theorem wasm_process {World : Type} (host : Host World)
    (targetHost : HostEnv (Observed World)) (world : Observed World) (fuel : Nat)
    (valid : targetHost.Satisfies Demos.RunningSumFp.module (hostSpec host)) :
    ∃ m, Encoding.decode (binary_file% "../../build/x86/commands/sumfp.wasm") = .ok m ∧
      (run fuel m startIndex (initialStore world) [] targetHost ≠ .OutOfFuel →
       ProcessEntryRunResult (observedHost host) begin process world
         (run fuel m startIndex (initialStore world) [] targetHost)) :=
  ⟨_, input_file_decode, run_initial host targetHost world fuel valid⟩

#print axioms wasm_process

open LeanExe.Pipeline LeanExe.Runtime
open Demos.StreamFold (StreamPosition StreamHost stdoutWords)

/-- For a stream with the stated bounds, every sufficiently fueled run
of the decoded file prints the running binary64 totals and exits. -/
theorem wasm_stdout {World : Type} (host : Host World)
    (targetHost : HostEnv (Observed World)) (world : Observed World)
    (rep : StreamPosition → World → Prop) (streams : StreamHost host rep)
    {position : StreamPosition} (represented : rep position world.world)
    (events : world.events = []) (empty : position.output = [])
    (short : ShortLines position.input) {L : Nat} (limits : InputLimits L position.input)
    (valid : targetHost.Satisfies Demos.RunningSumFp.module (hostSpec host))
    (room : 4096 + limitMemory L ≤ 65536 * 65535) (accepted : ExitAccepted host rep) :
    ∃ m numbers status,
      Encoding.decode (binary_file% "../../build/x86/commands/sumfp.wasm") = .ok m ∧
      InputValues position.input numbers status ∧
      ∃ bound, ∀ fuel ≥ bound, ∃ final,
        run fuel m startIndex (initialStore world) [] targetHost = .Trap final exitTrap ∧
          stdoutWords final.host.events = cumulativeOutput numbers ∧
          host.exited final.host.world = some status := by
  obtain ⟨numbers, status, input, result⟩ := initial_terminates_fp host targetHost world rep
    streams represented events empty short limits valid room accepted
  exact ⟨_, numbers, status, input_file_decode, input, result⟩

#print axioms wasm_stdout

def executable : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp", file_size% "build/x86/commands/sumfp"⟩

theorem linked : Preserved objectFile executable .code ∧ Preserved objectFile executable .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable :=
  artifacts input_file_decode linked (by decide +kernel)

#print axioms files

theorem exact_object : Native.Object.compileObject
    (binary_file% "../../build/x86/commands/sumfp.wasm") = .ok objectFile.contents :=
  (files.compile_iff (by decide +kernel)).mpr ⟨image_entries, image_entries_eq, image⟩

#print axioms exact_object

theorem wired : Command.Wired Demos.RunningSumFp.module objectFile executable
    startIndex :=
  Command.wired rfl rfl (by decide +kernel)

#print axioms wired

theorem guest : Command.Guest Demos.RunningSumFp.module objectFile executable
    startIndex :=
  ⟨Native.Object.Info.linked files (by decide +kernel) Demos.RunningSumFp.command.validity exact_object,
    wired, by decide +kernel⟩

#print axioms guest

theorem stack {src : ByteArray} {e : Disk} (a : Artifacts src Demos.RunningSumFp.module objectFile e) :
    Execution.Depth.Limit Demos.RunningSumFp.module (linkedImage objectFile e)
      startIndex 15536 := by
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
    (short : ShortLines position.input) {L : Nat} (limits : InputLimits L position.input)
    (valid : h.env.Satisfies Demos.RunningSumFp.module (hostSpec host))
    (room : 4096 + limitMemory L ≤ 65536 * 65535) (accepted : ExitAccepted host rep)
    {X : _root_.X86.Demo.Setting} {s : Execution.Site} {x : Execution.Machine}
    (call : Command.Invocation Demos.RunningSumFp.module objectFile executable 15536 X s h world x) :
    ∃ numbers status final, InputValues position.input numbers status ∧
      Command.Trapped Demos.RunningSumFp.module objectFile executable startIndex 15536
        X s h world x final (.host exitTrap) (h.failure exitTrap) ∧
      stdoutWords final.host.events = cumulativeOutput numbers ∧
      host.exited final.host.world = some status := by
  obtain ⟨numbers,status,input,fuel,result⟩ := initial_terminates_fp host h.env world rep
    streams represented events empty short limits valid room accepted
  obtain ⟨final,run,out,code⟩ := result fuel (Nat.le_refl _)
  exact ⟨numbers,status,final,input,guest.exit (stack files) call run,out,code⟩

#print axioms guest_stdout

theorem dispatch : Command.Dispatches objectFile executable startIndex :=
  wired.dispatch

#print axioms dispatch

end LeanExe.X86.SumFpFile
