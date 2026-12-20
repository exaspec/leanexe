module

public import DirectX86.TypedPartial

/-! A successful source execution supplies the iteration bound. Each
fragment restores a typed stack and gives an actual machine path. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts : List ValueType} {p : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {lim : Depth} {ws : Words} {vs : List Value}

theorem Fragment.conditionThen (label : Nat) (q : Program) (s : Fragment m im entry arity n body ps off ts p)
    (safe : ts.length ≤ s.floor) (result : s.out = .i32 :: ts)
    (children : Ready m im e pos s.need lim) (fit : Fits ws ps.length ts vs)
    (limit : lim.allows fuel)
    (ends : exec fuel m st (state ps ws vs) (p ++ .br_if label :: q) host ≠ .OutOfFuel) :
    ∃ (us : Words) (x : UInt32), us (ps.length+ts.length) = x.toUInt64 ∧ Fits us ps.length ts vs ∧
      exec fuel m st (state ps ws vs) (p ++ .br_if label :: q) host =
        (if x = 0 then exec fuel m st (state ps us vs) q host else .Break label st (state ps us vs)) ∧
      SegmentRun m im e pos entry arity ps.length n body s.last off s.need ws us lim := by
  rw [exec_append] at ends ⊢
  have ok : exec fuel m st (state ps ws vs) p host ≠ .OutOfFuel := by
    intro bad
    rw [bad] at ends
    exact ends rfl
  obtain ⟨us, ys, valid, holds, step, path⟩ := s.run children fit limit ok
  rw [result] at valid
  cases valid with
  | @cons _ _ v tail top inputs =>
    have eq := holds ts.length safe
    rw [fit.length, Nat.sub_self, List.drop_zero, List.length_cons, inputs.length,
      Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero] at eq
    subst tail
    let x := low32 (us (ps.length+ts.length))
    refine ⟨us, x, top.clean.symm, inputs, ?_, path⟩
    rw [step] at ends ⊢
    change exec fuel m st (state ps us (v :: vs)) (.br_if label :: q) host = _
    rw [← top.read]
    cases fuel with
    | zero =>
      change exec 0 m st (state ps us (v :: vs)) (.br_if label :: q) host ≠ .OutOfFuel at ends
      exact False.elim (ends (by rw [exec, execOne.eq_def]))
    | succ f =>
      unfold x
      by_cases zero : low32 (us (ps.length+ts.length)) = 0 <;>
        simp [exec, execOne.eq_def, state, decode, zero]

theorem Fragment.condition (s : Fragment m im entry arity n body ps off ts p)
    (safe : ts.length ≤ s.floor) (result : s.out = .i32 :: ts)
    (children : Ready m im e pos s.need lim) (fit : Fits ws ps.length ts vs)
    (limit : lim.allows fuel)
    (ends : exec fuel m st (state ps ws vs) (p ++ [.br_if 0]) host ≠ .OutOfFuel) :
    ∃ (us : Words) (x : UInt32), us (ps.length+ts.length) = x.toUInt64 ∧ Fits us ps.length ts vs ∧
      exec fuel m st (state ps ws vs) (p ++ [.br_if 0]) host =
        (if x = 0 then .Fallthrough st (state ps us vs) else .Break 0 st (state ps us vs)) ∧
      SegmentRun m im e pos entry arity ps.length n body s.last off s.need ws us lim := by
  obtain ⟨us, x, value, inputs, step, path⟩ := s.conditionThen 0 [] safe result children fit limit ends
  exact ⟨us, x, value, inputs, by simpa only [exec] using step, path⟩

#print axioms Fragment.condition

end LeanExe.X86.Native.Typed
