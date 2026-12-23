module

public import DirectX86.SourceSequence

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

theorem branchTarget_exists {cs : List ControlFrame} (ok : i ≤ cs.length)
    (safe : ∀ c ∈ cs, c.kind.isThrowing = false) :
    ∃ p after values, branchTarget? n i cs vs = some (p,after,values) := by
  induction cs generalizing i with
  | nil =>
    have : i = 0 := Nat.eq_zero_of_le_zero ok
    subst i
    exact ⟨_,_,_,rfl⟩
  | cons hd tl ih =>
    cases i with
    | zero =>
      have good := safe hd (.head _)
      cases hd with
      | mk kind => cases kind <;> first | contradiction | exact ⟨_,_,_,rfl⟩
    | succ i => exact ih (Nat.le_of_succ_le_succ ok) fun c mem => safe c (.tail _ mem)

theorem Frame.bound (hit : f.labels[i]? = some ts) : i ≤ f.control.length := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [f.depth] at h
  exact Nat.le_of_lt_succ h

theorem Checks.br (hit : f.labels[i]? = some ts) :
    Checks e (n+1) f (.br i) (input ++ ts) output := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨_,_,top⟩ := args.split
  obtain ⟨_,_,_,target⟩ := branchTarget_exists (vs := vs) (n := f.results.length)
    (Frame.bound hit) f.ordinary
  rw [execOne.eq_def]
  exact .branch ok loc hit top.take ⟨_,_,_,target,.single (.br target)⟩

theorem Checks.brIf (hit : f.labels[i]? = some ts) :
    Checks e (n+1) f (.br_if i) (ts ++ [.i32]) ts := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨xs,top,flag⟩ := args.split
  obtain ⟨v,eq,ty⟩ := flag.one
  change vs = _ at eq
  subst vs
  obtain ⟨x,rfl⟩ := type_i32 ty
  by_cases zero : x = 0
  · subst x
    rw [execOne.eq_def]
    exact .fall ok loc top (.single .brIfZero)
  · obtain ⟨_,_,_,target⟩ := branchTarget_exists (vs := xs) (n := f.results.length)
      (Frame.bound hit) f.ordinary
    have eq : execOne (n+1) e.m st ⟨ps,ls,.i32 x::xs⟩ (.br_if i) e.h.env =
        .Break i st ⟨ps,ls,xs⟩ := by
      rw [execOne.eq_def]
      simp
    rw [eq]
    exact .branch ok loc hit top.take ⟨_,_,_,target,.single (.brIf zero target)⟩

theorem Checks.ret : Checks e (n+1) f .ret (input ++ f.results) output := by
  intro st l base p ok loc args
  obtain ⟨_,_,top⟩ := args.split
  rw [execOne.eq_def]
  refine Eval.leave ok top.take ?_
  unfold Env.active Env.endCall
  cases eq : f.calls with
  | nil =>
    have step := Step.returnFromFunction (store := e.store st) (locals := l) (code := p)
      (arity := f.results.length) (remainder := []) (controls := f.control)
    simpa only [Env.backTo,List.append_nil] using Path.single (tag := .exit []) step
  | cons c cs =>
    exact .single (.returnFromCallExplicit (f.same c (by rw [eq]; exact .head _)))

#print axioms Checks.br
#print axioms Checks.brIf
#print axioms Checks.ret

end LeanExe.X86.Execution.Fuel
