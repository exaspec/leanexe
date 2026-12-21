module

public import DirectX86.DepthState

@[expose] public section

namespace LeanExe.X86.Execution.Depth
open Wasm Wasm.SmallStep

set_option maxRecDepth 12000

set_option maxHeartbeats 4500000

variable {peak : Nat → Nat} {n : Nat} {p q : Program} {i : Wasm.Instruction} {cs : List ControlFrame}
variable {α : Type} {m : Wasm.Module} {im : Native.Image} {k : Nat}
    {fs : List CallFrame} {s : List Activation} {r : RuntimeEnv α}

theorem unchanged (other : ∀ j, i ≠ .call j) : live m im s (.instruction i) = s := by
  unfold live
  split
  · rename_i eq
    exact False.elim (other _ (StepKind.instruction.inj eq))
  · contradiction
  · rfl

theorem Unwinding.step {x y : Config α} {kind : StepKind}
    (act : SmallStep.Step x kind y) (h : Unwinding m peak k x) :
    live m im s kind = s ∧ Unwinding m peak k y := by
  obtain ⟨expr,store⟩ := x
  cases expr with
  | done | trapped => cases act
  | running t =>
    obtain ⟨locals,code,arity,rest,control,calls⟩ := t
    cases code
    case cons => contradiction
    cases control
    case nil => contradiction
    obtain ⟨throwing,_,_,active⟩ := h
    cases act
    case exitControl hkind => cases throwing.symm.trans hkind
    case unwindExceptionFrame | unwindNestedException =>
      exact ⟨rfl,throwing,_,_,active.exit⟩
    case catchException =>
      obtain ⟨_,_,_,bad,_⟩ := active.room
      contradiction
    case unwindExceptionCall => exact ⟨rfl,throwing,_,_,active.returning.2⟩
    case uncaughtException => exact ⟨rfl,trivial⟩

theorem preserve {x y : Config α} {kind : StepKind}
    (b : Bound m im peak) (act : SmallStep.Step x kind y) (h : Invariant m peak k s x) :
    Invariant m peak k (live m im s kind) y := by
  rcases h with h | ⟨fits,unwind⟩
  case inr =>
    obtain ⟨eq,next⟩ := unwind.step (im := im) (s := s) act
    exact .inr ⟨by rw [eq]; exact fits, next⟩
  cases act <;> simp only [Normal] at h
  case callHostThrow => exact .inr ⟨h.fits, rfl, _, _, h⟩
  all_goals left; simp only [Normal]
  all_goals first | exact h.next | exact h.fits | skip
  case exitControl => exact h.exit
  case call =>
    rename_i defined found
    exact h.call b defined found rfl rfl rfl
  case callCrossInstance =>
    rename_i imp _ missing _ _ _
    rw [h.same] at imp
    exact False.elim ((Nat.not_le_of_lt (Nat.lt_of_lt_of_le imp h.resolved)) missing)
  case returnFromCallExplicit | returnFromCallFallthrough => exact h.returning.2
  case returnFromCallCrossInstanceExplicit | returnFromCallCrossInstanceFallthrough =>
    rename_i other
    exact False.elim (other h.returning.1)
  case block | loop =>
    apply Active.enter h
    · rfl
    · rfl
    · rfl
    · exact fun _ _ v => v
  case iff =>
    rename_i selected
    apply Active.enter h
    · rfl
    · rfl
    · rfl
    intro n test ok
    obtain ⟨yes, no⟩ := Bool.and_eq_true_iff.mp ok
    rw [selected]
    split <;> assumption
  case br | brIf | brTable | brOnNullBranch | brOnNonNullBranch | gcBranch =>
    rename_i jump
    exact h.branch jump
  case unwindExceptionFrame | unwindNestedException | catchException | unwindExceptionCall =>
    exact False.elim (h.noException (by assumption))
  case scalarFloat0 | scalarFloat1 | scalarFloat2 | scalarTruncSuccess | scalarTruncTrap =>
    rw [unchanged (by intro j eq; subst_vars; contradiction)]
    first | exact h.next | exact h.fits
  case memoryCopyBetween =>
    simp only [setMemoryAt]
    split <;> exact h.next
  all_goals exact False.elim (h.excluded (by intros; rfl))

#print axioms preserve

end LeanExe.X86.Execution.Depth
