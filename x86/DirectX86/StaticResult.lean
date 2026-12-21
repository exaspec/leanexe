module

public import DirectX86.StaticDispatch
public import DirectX86.Schedule
public import DirectX86.Within

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Demos.RunningSum Verified.Wasi
open Demos.StreamFold (stdoutWords)

variable {sys : System} {X : Setting} {im : Native.Image} {top : Nat} {x y : Machine}
    {input : List UInt8} {values : List Int} {status : UInt64} {final : Wasm.Store Guest}

def stdout (values : List Int) := raw ((prefixTotals 0 values).flatMap integerEncoding)

def Printed (expected : Log) (values : List Int) (log : Log) :=
  log = expected ∧ Linux.output 1 log = stdout values

def Finished (X : Setting) (expected : Log) (values : List Int) (status : UInt64) (x : Machine) :=
  Printed expected values x.v.trace ∧ Exits X status.toUInt32.toBitVec x.a x.v

theorem bytes_output {log : Log} (words : outputWords log = cumulativeOutput values) :
    Linux.output 1 log = stdout values := by
  have eq := congrArg (List.map (fun w : UInt64 => w.toUInt8.toBitVec)) words
  simpa [outputWords, wordOfByte, cumulativeOutput, integerWords, stdout, raw,
    List.map_flatMap, Function.comp_def] using eq

theorem accepted {why : Wasm.SmallStep.TrapReason} {rc : UInt32}
    (message : why.message = exitTrap) (recorded : reported (sys.host X) why = some rc) :
    rc = 256 := by
  cases why <;> simp [reported] at recorded
  all_goals simp [Wasm.SmallStep.TrapReason.message, exitTrap] at message
  subst_vars
  rfl

theorem toExit {expected : Log} {a : Source Guest} {out : Wasm.SmallStep.ObservableOutcome}
    (decoded : InputValues (input.map UInt8.toUInt64) values status)
    (resultEq : result a out = .Trap final exitTrap)
    (trace : final.host.world.log = expected)
    (printed : stdoutWords final.host.events = cumulativeOutput values)
    (exited : final.host.world.exit = some status)
    (post : matchesResult sum im X (site top) (sys.host X) x a.config.store.wasm out y) :
    Process X sys (Finished X expected values status) y := by
  cases out with
  | done => cases resultEq
  | trapped why =>
    obtain ⟨same, message⟩ := Wasm.Result.Trap.inj resultEq
    subst final
    obtain ⟨rc, reportedEq, ret⟩ := post
    have eq := accepted message reportedEq
    subst rc
    have state : Consistent X a.config.store.wasm.host y.v := ret.world
    have clean : a.config.store.wasm.host.world.status = status.toUInt32 := by
      unfold Files.status
      rw [exited]
      rcases decoded.status with rfl|rfl <;> decide
    have saved := state.status .read (.inl rfl)
    rw [clean] at saved
    refine Process.ofPath (finish (a := y.a) (rc := 256) (status := status.toUInt32.toBitVec)
      state.code ret.rip ret.status (fun _ => saved)) ?_
    rintro b v ⟨rfl, exit⟩
    exact .done ⟨⟨state.log.trans trace, bytes_output (state.output.trans printed)⟩, exit⟩

#print axioms bytes_output
#print axioms toExit

end LeanExe.X86.StaticSum
