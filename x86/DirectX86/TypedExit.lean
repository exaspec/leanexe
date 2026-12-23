module

public import DirectX86.TypedLoopCheck

/-! All three successful ways to leave a function agree on the returned word and the caller suffix. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {ws us : Words} {vs ys : List Value} {lim : Depth}
    {t : ValueType} {ls : List Mark} {pcs : List Nat} {floor stop last pc : Nat}

theorem rootShallow (t : ValueType) : Shallow [⟨[],[t]⟩] 0 := by
  intro j l eq
  cases j with
  | zero => simp at eq; subst l; exact Nat.le_refl _
  | succ => simp at eq

theorem Landing.finish {fn : Function} {out : Option (List ValueType)} {c : Continuation α}
    {args : List Value} (rest : List Value)
    (h : Landing st ps t stop [⟨[],[t]⟩] [stop] 0 [] last out us pc c)
    (size : args.length = fn.numParams) (result : fn.results = [t])
    (dest : last = stop) (shape : Matches out [t]) :
    pc = stop ∧ ∃ v, Encodes t (us ps.length) v ∧
      Control.finish m host fuel fn (args ++ rest) c = .Success (v :: rest) st := by
  cases h with
  | done atEnd eq fit _ =>
    rw [shape _ eq] at fit
    cases fit with
    | @cons _ _ v vs top tail =>
      cases tail
      exact ⟨atEnd.trans dest, v, top, by simp [Control.finish, state, result, ← size]⟩
  | jump edge =>
    cases edge with
    | ret eq top =>
      exact ⟨eq, _, top, by simp [Control.finish, result, ← size]⟩
    | @br j l xs found eq fit =>
      cases j with
      | succ => simp at found
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst l
        cases xs with
        | nil => cases fit
        | cons v tail =>
          cases fit with
          | cons top _ =>
            exact ⟨eq, v, top, by simp [Control.finish, state, result, ← size]⟩

#print axioms Landing.finish

end LeanExe.X86.Native.Typed
