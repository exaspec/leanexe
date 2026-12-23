module

public import TestSupport.M7.Kalman
public import LeanExe.M7.Proof.Step
public import LeanExe.M7.Proof.Bound

@[expose] public section
namespace TestSupport.M7.Kalman

open Wasm LeanExe.M7 LeanExe.Pipeline Library.Numerics.Filters.Kalman

/-- The emulator uses CMSDK UART0 and the Nucleo board uses USART3. -/
def entry (board : Bool) : Nat := if board then 7 else 6

def request (board : Bool) := if board then usart else cmsdk

theorem covered (board : Bool) :
    reachCovered compiled.module (entry board) = true ∧
    usesArea compiled.module (entry board) = false ∧
    staticCost compiled.module (entry board) = some 1487 := by
  cases board <;> decide +kernel

theorem stack (board : Bool) : stackBound compiled.module (entry board) = 328 := by
  cases board <;> decide +kernel

theorem call (board : Bool) :
    StepCall compiled.module (entry board) (fun s : UInt64 => [s]) (request board)
      (fun _ _ => True) := by
  cases board
  · exact stepCall_of_implementsA (tick := cmsdk) (fun _ => rfl)
      compiled.cmsdk.implements (fun _ _ _ => trivial) (covered false).2.1
  · exact stepCall_of_implementsA (tick := usart) (fun _ => rfl)
      compiled.usart.implements (fun _ _ _ => trivial) (covered true).2.1

/-- One generated Thumb call returns the next state and register request
in at most 1487 model steps. Peripheral service and waiting are outside the call. -/
theorem request_step (board : Bool) {P : Platform} {σ : Nat → UInt32}
    {code : UInt32 → Option UInt16} {base limit dev : UInt32} {is : List Instr}
    (hg : genProgram compiled.module (entry board) [51203] base limit dev udivmod64 = .ok is)
    (hcode : CodeAt code base is) (hev : base.toNat % 2 = 0) {st : Store Unit} {heap : Heap}
    (hat : heap.At st) (hcap : st.memoryCap compiled.module 0 ≤ 65535) (s v : UInt64)
    (ms : State) (hpc : ms.pc = after base (mainSize [51203])) (hlr : ms.lr % 2 = 1)
    (hstk : StackOk P limit 2 328 ms)
    (hargs : WordsAt ms [s, v]) :
    ∃ ms', Steps P σ code 1487 ms ms' ∧ ms'.pc = ms.lr &&& 0xFFFFFFFE ∧
      ms'.sp = ms.sp ∧ ms'.lr = ms.lr ∧ ms'.trace = ms.trace ∧ ms'.reads = ms.reads ∧
      (∀ a : UInt32, ms.sp.toNat + 16 ≤ a.toNat → ms'.mem a = ms.mem a) ∧
      WordsAt ms' [(request board s v).1, (request board s v).2] ∧
      ∃ (st' : Store Unit) (heap' : Heap), heap'.At st' ∧ st'.memoryCaps = st.memoryCaps := by
  obtain ⟨hc,ha,hcost⟩ := covered board
  obtain ⟨f,ms',run,pc,sp,lr,tr,rd,mem,args,st',heap',hat',-,caps,-⟩ :=
    step_call_steps (P := P) (σ := σ) (s0 := [51203])
      (words := fun w : UInt64 => [w]) (tick := request board) (J := fun _ _ => True) (fun _ => rfl)
      (call board) rfl hg hcode hev hc hat trivial hcap s v ms hpc hlr (by rw [stack board]; exact hstk)
      (areaHolds_none ha) hargs
  exact ⟨ms', run.mono (costRun_le_staticCost rfl hcost f _ _), pc, sp, lr,
    tr, rd, mem, args, st', heap', hat', caps⟩

#print axioms request_step
end TestSupport.M7.Kalman
