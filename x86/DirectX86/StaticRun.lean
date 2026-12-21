module

public import DirectX86.StaticResult

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Demos.RunningSum Verified.Wasi
open Demos.StreamFold (stdoutWords)

variable {sys : System} {X : Setting} {im : Native.Image} {top : Nat} {x : Machine}
    {input : List UInt8} {values : List Int} {status : UInt64} {e : Link.Disk} {expected : Log}
    {z : Guest} {code : Bits 32} {fuel : Nat}

def stackUse : Nat := 12560

def Budgeted (im : Native.Image) (sys : System) : Prop :=
  ∀ a, beginCall sum im sys.env 23 (initial emptyFiles) [] a → Within sum im stackUse a

def StartResult (sys : System) (values : List Int) (status : UInt64) (expected : Log) : Prop :=
  ∃ bound final, (∀ fuel ≥ bound, Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env =
    .Trap final exitTrap) ∧ final.host.world.log = expected ∧
    stdoutWords final.host.events = cumulativeOutput values ∧
    final.host.world.exit = some status

theorem source {rank : Log → Nat} (ok : Reliable sys input rank)
    (bounds : InputBounds (input.map UInt8.toUInt64))
    {L D : Nat} (limits : InputLimits L D (input.map UInt8.toUInt64))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535) :
    ∃ vs code log, InputValues (input.map UInt8.toUInt64) vs code ∧ StartResult sys vs code log := by
  obtain ⟨vs, code, parsed, fuel, ends⟩ :=
    initial_terminates_integer sys.streams sys.env emptyFiles (represents input rank)
      ok.stream (position := position input rank []) rfl rfl rfl bounds limits sys.sum_valid
      room (sys.exits input rank)
  obtain ⟨final, run, printed, exited⟩ := ends fuel (Nat.le_refl fuel)
  rw [start_index] at run
  refine ⟨vs, code, final.host.world.log, parsed, fuel, final, ?_, rfl, printed, exited⟩
  intro k ge
  exact (Wasm.run_fuel_mono ge (by rw [run]; simp)).trans run

theorem guestResult (entry : CorrectAt sum im X (site top) (sys.host X) x 23
      (initial emptyFiles) []) (fits : Budgeted im sys)
    (ends : ExitResult (Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env) z code) :
    Process X sys (Finished X (SameIO z) code) x := by
  obtain ⟨a,start,corresponds,sim⟩ := entry
  have sourcePath : Corresponds sum im a (Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env) :=
    corresponds fuel
  rcases sourcePath with empty | ⟨_,xs,last,out,path,term,eq⟩
  · rw [empty] at ends
    cases ends
  have enough : stackUse ≤ budget := by decide
  have execution := sim.finish xs last out (((fits a start).take path).weaken enough) term
  rw [← eq] at ends
  exact (runGuest execution).bind fun _ post => toExit ends post

theorem Launch.outcome (launch : Launch e X top x) (disk : Layout e im) (clean : x.v.trace = [])
    (implements : Implements sum im) (fits : Budgeted im sys)
    (ends : ExitResult (Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env) z code) :
    Process X sys (Finished X (SameIO z) code) x := by
  refine (Process.of_silent (launch.toGuest disk)).bind ?_
  intro y arrived
  have entry := implements (sys.host X) X (site top) y 23 (initial emptyFiles) []
    (sys.resolved sum_imports) (sys.stable X) (sys.responsive im X sum_imports)
    (launch.start disk clean sys arrived) (launch.ready disk arrived emptyFiles).rip
    (fun _ _ _ _ path => by
      rw [launch.stack.stackBytes]
      exact path.fits)
  exact guestResult entry fits ends

theorem Launch.result (launch : Launch e X top x) (disk : Layout e im) (clean : x.v.trace = [])
    (implements : Implements sum im) (fits : Budgeted im sys)
    (parsed : InputValues (input.map UInt8.toUInt64) values status)
    (ends : StartResult sys values status expected) :
    Process X sys (Finished X (Printed expected values) status.toUInt32.toBitVec) x := by
  obtain ⟨fuel,final,all,trace,printed,exited⟩ := ends
  have ok : ExitResult (Wasm.run fuel sum 23 (initial emptyFiles) [] sys.env)
      final.host status.toUInt32.toBitVec := by
    rw [all fuel (Nat.le_refl _)]
    have saved : final.host.world.status = status.toUInt32 := by
      unfold Files.status
      rw [exited]
      rcases parsed.status with rfl|rfl <;> decide
    simpa [saved] using (ExitResult.trap (st := final) (msg := exitTrap))
  refine (Launch.outcome launch disk clean implements fits ok).bind ?_
  rintro y ⟨⟨log,out⟩,exit⟩
  exact .done ⟨⟨log.trans trace,bytes_output (out.trans printed)⟩,exit⟩

#print axioms Launch.outcome
#print axioms Launch.result
#print axioms source

end LeanExe.X86.StaticSum
