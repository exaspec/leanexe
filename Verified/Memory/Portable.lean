module

public import Verified.ScalarControl

@[expose] public section

/-! Moving one scalar function out of a compiled module. The equality compares
the same store and fuel in two different modules. Store uniformity alone would
also allow calls to pure helpers in the old module. -/

namespace Verified.Memory

open Wasm

structure PortableOp (i : Instruction) : Prop where
  same : ∀ (m n : Module) (fuel : Nat) (host : HostEnv Unit) (st : Store Unit) (s : Locals),
    execOne fuel m st s i host = execOne fuel n st s i host
  safe : ∀ m, OneNoReturnCall m i

structure Portable (code : Program) : Prop where
  same : ∀ (m n : Module) (fuel : Nat) (host : HostEnv Unit) (st : Store Unit) (s : Locals),
    exec fuel m st s code host = exec fuel n st s code host
  safe : ∀ m, CodeNoReturnCall m code

theorem Portable.nil : Portable [] := by
  refine ⟨?_, CodeNoReturnCall.nil⟩
  intros
  simp only [exec]

theorem Portable.cons {i : Instruction} {tail : Program}
    (first : PortableOp i) (rest : Portable tail) : Portable (i :: tail) := by
  refine ⟨?_, fun m => CodeNoReturnCall.cons (first.safe m) (rest.safe m)⟩
  intro m n fuel host st s
  simp only [exec]
  rw [first.same m n fuel host st s]
  cases execOne fuel n st s i host with
  | Fallthrough state after => exact rest.same m n fuel host state after
  | _ => rfl

variable {body left right : Program}

theorem Portable.block (h : Portable body) (ps rs : Nat) (pt rt : List ValueType) :
    PortableOp (.block ps rs body pt rt) := by
  refine ⟨?_, fun m => OneNoReturnCall.block (h.safe m) ps rs pt rt⟩
  intro m n fuel host st s
  cases fuel with
  | zero => simp only [execOne.eq_def]
  | succ fuel =>
    simp only [execOne.eq_def]
    rw [h.same m n fuel host st s]

theorem Portable.loop (h : Portable body) (ps rs : Nat) (pt rt : List ValueType) :
    PortableOp (.loop ps rs body pt rt) := by
  refine ⟨?_, fun m => OneNoReturnCall.loop (h.safe m) ps rs pt rt⟩
  intro m n fuel
  induction fuel with
  | zero => intros; simp only [execOne.eq_def]
  | succ fuel ih =>
    intro host st s
    rw [execOne_loop_succ fuel m st s host ps rs body pt rt,
      execOne_loop_succ fuel n st s host ps rs body pt rt, h.same m n fuel host st s]
    cases exec fuel n st s body host with
    | Break label state after =>
      cases label with
      | zero => exact ih host state _
      | succ _ => rfl
    | _ => rfl

theorem Portable.ite (a : Portable left) (b : Portable right) {c : Prop} [Decidable c] :
    Portable (if c then left else right) := by
  split
  · exact a
  · exact b

theorem Portable.iff (a : Portable left) (b : Portable right)
    (ps rs : Nat) (pt rt : List ValueType) : PortableOp (.iff ps rs left right pt rt) := by
  refine ⟨?_, fun m => OneNoReturnCall.iff (a.safe m) (b.safe m) ps rs pt rt⟩
  intro m n fuel host st s
  cases fuel with
  | zero => simp only [execOne.eq_def]
  | succ fuel =>
    simp only [execOne.eq_def]
    split
    next _ condition values _ =>
      rw [(a.ite b (c := condition ≠ 0)).same m n fuel host st { s with values := values }]
    next => rfl

end Verified.Memory
