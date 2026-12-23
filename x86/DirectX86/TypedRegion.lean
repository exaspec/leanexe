module

public import DirectX86.TypedWhile

/-! Enter and leave a structured scope containing native calls, retaining
the surrounding prefix and all its call reservations. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off idx count pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {t : ValueType}
    {lim : Depth} {ws : Words} {vs : List Value}

theorem Fragment.exit (s : Fragment m im entry arity n body ps off ts p)
    (safe : ts.length ≤ s.floor) (size : s.out.length = count+ts.length)
    (children : Ready m im e pos s.need lim) (fit : Fits ws ps.length ts vs)
    {α : Type} {fuel : Nat} {st : Store α} {host : HostEnv α}
    (limit : lim.allows fuel) (ends : exec fuel m st (state ps ws vs) p host ≠ .OutOfFuel) :
    ∃ us ys, Fits us ps.length s.out ys ∧ Holds ts.length vs ys ∧ ys.take count ++ vs = ys ∧
      exec fuel m st (state ps ws vs) p host = .Fallthrough st (state ps us ys) ∧
      SegmentRun m im e pos entry arity ps.length n body s.last off s.need ws us lim := by
  obtain ⟨us, ys, result, keep, eval, path⟩ := s.run children fit limit ends
  refine ⟨us, ys, result, fun i bound => keep i (bound.trans safe), ?_, eval, path⟩
  have tail := keep ts.length safe
  rw [fit.length, result.length, size, Nat.sub_self, Nat.add_sub_cancel, List.drop_zero] at tail
  rw [tail, List.take_append_drop]

def Fragment.enclose (loop : Bool) (count : Nat) (rs : List ValueType)
    (s : Fragment m im entry arity n body ps off ts p) :
    Option (Fragment m im entry arity n body ps off ts
      [if loop then .loop 0 count p [] rs else .block 0 count p [] rs]) :=
  if ok : count = rs.length ∧ s.out = rs.reverse ++ ts ∧ ts.length ≤ s.floor then
    let flat : Flat.One (if loop then .loop 0 count p [] rs else .block 0 count p [] rs) := by
      split
      · exact Flat.loop s.packed
      · exact Flat.block s.packed
    some ⟨s.last, s.out, ts.length, s.need, Flat.cons flat Flat.empty, by
      intro e pos lim children ws vs fit α fuel st host limit ends
      cases fuel with
      | zero => simp [exec, execOne.eq_def] at ends
      | succ f =>
        have size : s.out.length = count+ts.length := by simp [ok.1, ok.2.1]
        have inner : exec f m st (state ps ws vs) p host ≠ .OutOfFuel := by
          intro bad
          cases loop <;> simp only [Bool.false_eq_true, ↓reduceIte] at ends <;>
            rw [exec, execOne.eq_def] at ends <;> simp [bad] at ends
        obtain ⟨us, ys, result, keep, tail, eval, path⟩ :=
          s.exit ok.2.2 size children fit (Depth.down limit (Nat.le_succ _)) inner
        refine ⟨us, ys, result, keep, ?_, path⟩
        cases loop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          rw [exec, execOne.eq_def] <;> simp only [eval, exec] <;> simp [state, tail]⟩
  else none

#print axioms Fragment.enclose

end LeanExe.X86.Native.Typed
