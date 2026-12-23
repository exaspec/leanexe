module

public import DirectX86.StaticDispatch
public import DirectX86.Schedule
public import DirectX86.CommandStart

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Demos.RunningSum Verified.Wasi
open Demos.StreamFold (stdoutWords)

variable {sys : System} {X : Setting} {im : Native.Image} {top : Nat} {x y : Machine}
    {values : List Int} {final : Wasm.Store Guest} {z : Guest} {code : Bits 32}

def stdout (values : List Int) := raw ((prefixTotals 0 values).flatMap integerEncoding)

def Printed (expected : Log) (values : List Int) (log : Log) :=
  log = expected ∧ Linux.output 1 log = stdout values

inductive ExitResult : Wasm.Result Guest → Guest → Bits 32 → Prop
  | success {vs st} : ExitResult (.Success vs st) st.host 0
  | trap {st msg} : ExitResult (.Trap st msg) st.host
      (if msg = exitTrap then st.host.world.status.toBitVec else 126)

def SameIO (z : Guest) (log : Log) :=
  log = z.world.log ∧ outputWords log = stdoutWords z.events

def Finished (X : Setting) (observe : Log → Prop) (code : Bits 32) (x : Machine) :=
  observe x.v.trace ∧ Exits X code x.a x.v

theorem bytes_output {log : Log} (words : outputWords log = cumulativeOutput values) :
    Linux.output 1 log = stdout values := by
  have eq := congrArg (List.map (fun w : UInt64 => w.toUInt8.toBitVec)) words
  simpa [outputWords, wordOfByte, cumulativeOutput, integerWords, stdout, raw,
    List.map_flatMap, Function.comp_def] using eq

private theorem afterReturn {rc : UInt32} {vs}
    (ret : Returned sum im X (site top) (sys.host X) x final rc vs y) :
    Process X sys (Finished X (SameIO final.host)
      (processStatus rc.toBitVec final.host.world.status.toBitVec)) y := by
  have state : Consistent X final.host y.v := ret.world
  refine Process.ofPath (finish (a := y.a) state.code ret.rip ret.status
    (fun _ => state.status .read (.inl rfl))) ?_
  rintro b v ⟨rfl,exit⟩
  exact .done ⟨⟨state.log,state.output⟩,exit⟩

theorem trapStatus {why : Wasm.SmallStep.TrapReason} {rc : UInt32}
    (recorded : reported (sys.host X) why = some rc) (saved : Bits 32) :
    processStatus rc.toBitVec saved = if why.message = exitTrap then saved else 126 := by
  by_cases eq : why.message = exitTrap
  · obtain ⟨_,rfl⟩ := Command.exit_reported eq recorded
    rw [ite_eq_left eq]
    rfl
  rw [ite_eq_right eq]
  cases why <;> simp [reported] at recorded
  all_goals subst rc; try rfl
  rename_i msg
  change msg ≠ exitTrap at eq
  change processStatus (failure msg).toBitVec saved = _
  unfold failure
  rw [ite_eq_right eq]
  split <;> rfl

theorem toExit {a : Source Guest} {out : Wasm.SmallStep.ObservableOutcome}
    (ends : ExitResult (result a out) z code)
    (post : matchesResult sum im X (site top) (sys.host X) x a.config.store.wasm out y) :
    Process X sys (Finished X (SameIO z) code) y := by
  cases out <;> simp only [result] at ends
  · cases ends
    exact afterReturn post
  · cases ends
    obtain ⟨rc,hit,ret⟩ := post
    rw [← trapStatus hit]
    exact afterReturn ret

#print axioms trapStatus
#print axioms toExit
#print axioms bytes_output

end LeanExe.X86.StaticSum
