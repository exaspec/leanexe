module

public import DirectX86.SyntaxState

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Syntax
open Wasm Wasm.SmallStep

set_option maxRecDepth 12000

variable {α : Type} {m : Module} {e : Fuel.Env α} {test : Wasm.Instruction → Bool}
    {i : Wasm.Instruction} {p q : Program} {n j : Nat} {cs : List ControlFrame}
    {fs : List CallFrame} {r : RuntimeEnv α} {f : ControlFrame} {caller : CallFrame}

theorem caught {tag args clause} {st : MachineStore α} :
    (prepareCatch tag args clause st).2.runtime = st.runtime := by cases clause <;> rfl

set_option maxHeartbeats 4500000 in
theorem preserve {x y : Config α} {kind : StepKind}
    (all : Checked m test) (act : SmallStep.Step x kind y) (h : Holds m test x) :
    Holds m test y := by
  cases act <;> simp only [Holds] at h ⊢
  all_goals try exact h.next
  case exitControl => exact h.exit
  case call =>
    rename_i found
    exact h.call all found rfl rfl rfl rfl
  case callCrossInstance =>
    rename_i imp _ missing _ _ _
    rw [h.same] at imp
    exact False.elim ((Nat.not_le_of_lt (Nat.lt_of_lt_of_le imp h.resolved)) missing)
  case callHostThrow => exact h.thrown rfl rfl
  case returnFromCallExplicit | returnFromCallFallthrough => exact h.returning.2
  case returnFromCallCrossInstanceExplicit | returnFromCallCrossInstanceFallthrough =>
    rename_i other
    exact False.elim (other h.returning.1)
  case block | loop => exact h.enter rfl rfl (fun _ ok => ok)
  case iff =>
    rename_i selected
    refine Active.enter h rfl rfl ?_
    intro nested ok
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    rw [selected]
    split <;> assumption
  case br | brIf | brTable | brOnNullBranch | brOnNonNullBranch | gcBranch =>
    rename_i jump
    exact h.branch jump
  case unwindExceptionFrame | unwindNestedException => exact h.unwind
  case catchException =>
    rename_i jump
    rw [caught]
    exact h.exit.exit.branch jump
  case unwindExceptionCall => exact h.unwindCall
  case memoryCopyBetween =>
    simp only [setMemoryAt]
    split <;> exact h.next
  all_goals exact False.elim (h.excluded (by intro; rfl))

#print axioms preserve

end LeanExe.X86.Execution.Sim.Syntax
