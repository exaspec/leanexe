module

public import DirectX86.TypedChain

/-! Enter and leave a structured scope containing native calls, retaining
the surrounding prefix and all its call reservations. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off idx count pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {t : ValueType}
    {ws : Words} {vs : List Value}

theorem Chain.exit (s : Chain m im entry arity n body ps off ts p)
    (safe : ts.length ≤ s.floor) (size : s.out.length = count+ts.length)
    (children : Children m im e pos s.need) (fit : Fits ws ps.length ts vs) :
    ∃ us ys d, Fits us ps.length s.out ys ∧ Holds ts.length vs ys ∧ ys.take count ++ vs = ys ∧
      (∀ {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α),
        exec (fuel+d+1) m st (state ps ws vs) p host =
          .Fallthrough st (state ps us ys)) ∧
      SegmentRun m im e pos entry arity ps.length n body s.last off s.need ws us := by
  obtain ⟨us, ys, d, result, keep, eval, path⟩ := s.run children fit
  refine ⟨us, ys, d, result, fun i bound => keep i (bound.trans safe), ?_, ?_, path⟩
  · have tail := keep ts.length safe
    rw [fit.length, result.length, size, Nat.sub_self, Nat.add_sub_cancel, List.drop_zero] at tail
    rw [tail, List.take_append_drop]
  · intro α fuel st host
    specialize eval fuel st host []
    rwa [List.append_nil, exec] at eval

def Chain.enclose (loop : Bool) (count : Nat) (rs : List ValueType)
    (s : Chain m im entry arity n body ps off ts p) :
    Option (Chain m im entry arity n body ps off ts
      [if loop then .loop 0 count p [] rs else .block 0 count p [] rs]) :=
  if ok : count = rs.length ∧ s.out = rs.reverse ++ ts ∧ ts.length ≤ s.floor then
    let flat : Flat.One (if loop then .loop 0 count p [] rs else .block 0 count p [] rs) := by
      split
      · exact Flat.loop s.packed
      · exact Flat.block s.packed
    some ⟨s.last, s.out, ts.length, s.need, Flat.cons flat Flat.empty, by
      intro e pos children ws vs fit
      have size : s.out.length = count+ts.length := by simp [ok.1, ok.2.1]
      obtain ⟨us, ys, d, result, keep, tail, eval, path⟩ := s.exit ok.2.2 size children fit
      refine ⟨_, _, d+1, result, keep, ?_, path⟩
      intro α fuel st host rest
      specialize eval fuel st host
      simp only [state] at eval
      rw [List.singleton_append, exec, ← Nat.add_assoc fuel d 1]
      cases loop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [execOne.eq_def] <;>
        simp only [eval, state, List.drop_zero, tail]⟩
  else none

#print axioms Chain.enclose

end LeanExe.X86.Native.Typed
