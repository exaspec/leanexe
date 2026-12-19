import Demos.RunningSumFp.Correct
import DirectX86.CommandProof
import DirectX86.ObjectFile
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

def objectFile : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp.o", file_size% "build/x86/commands/sumfp.o"⟩

def executable : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp", file_size% "build/x86/commands/sumfp"⟩

theorem linked : Preserved objectFile executable .code ∧ Preserved objectFile executable .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable :=
  artifacts input_file_decode linked (by decide +kernel)

#print axioms files

theorem wired : Command.Wired Demos.RunningSumFp.module objectFile executable
    startIndex :=
  Command.wired rfl rfl (by decide +kernel)

#print axioms wired

theorem dispatch : Command.Dispatches objectFile executable startIndex :=
  wired.dispatch

#print axioms dispatch

end LeanExe.X86.SumFpFile
