module

public import DirectX86.TypedNarrow
public import DirectX86.ControlFlatScope

/-! Support nested fallthrough paths without consuming the operand prefix
of the enclosing scope. Both arms can update locals. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {ws : Words} {vs : List Value} {n off last slot alt mid : Nat} {text : List Byte}
  {ps ts ds : List ValueType} {p q : Program} {f g d e count : Nat}

theorem Runs.skip (ok : jmpOK text off last = true) :
    Runs text n off last ws ws := by
  intro X base sp a v start
  exact transfer (mv := .stay) start ok

theorem Runs.choose {x : UInt32} (room : slot < n) (value : ws slot = x.toUInt64)
    (ok : testOK text off slot alt = true) :
    Runs text n off (if x = 0 then alt else off+16) ws ws := by
  intro X base sp a v start
  refine .more (Control.branch start room value ok) ?_
  rintro b w ⟨pc, kept, rfl⟩
  exact .done ⟨pc, kept, .refl⟩

theorem Span.exit (h : Span text ps n off last ts ds p f d)
    (safe : ts.length ≤ f) (size : ds.length = count+ts.length)
    (fit : Fits ws ps.length ts vs) :
    ∃ us ys, Fits us ps.length ds ys ∧ Holds ts.length vs ys ∧ ys.take count ++ vs = ys ∧
      (∀ {α : Type} (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α),
        exec (fuel+d+1) m st (state ps ws vs) p host =
          .Fallthrough st (state ps us ys)) ∧ Runs text n off last ws us := by
  obtain ⟨us, ys, result, keep, eval, path⟩ := h fit
  refine ⟨us, ys, result, fun i bound => keep i (bound.trans safe), ?_, ?_, path⟩
  · have tail := keep ts.length safe
    rw [fit.length, result.length, size, Nat.sub_self, Nat.add_sub_cancel,
      List.drop_zero] at tail
    rw [tail, List.take_append_drop]
  · intro α fuel m st host
    specialize eval fuel m st host []
    rwa [List.append_nil, exec] at eval

theorem Span.scope (h : Span text ps n off last ts ds p f d)
    (safe : ts.length ≤ f) (size : ds.length = count+ts.length)
    (loop : Bool) (rs : List ValueType) :
    Span text ps n off last ts ds
      [if loop then .loop 0 count p [] rs else .block 0 count p [] rs] ts.length (d+1) := by
  apply Span.one
  intro ws vs fit
  obtain ⟨us, ys, result, keep, tail, eval, path⟩ := h.exit safe size fit
  refine ⟨_, _, result, keep, ?_, path⟩
  intro α fuel m st host
  specialize eval fuel m st host
  simp only [state] at eval
  rw [← Nat.add_assoc]
  cases loop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [execOne.eq_def] <;>
    simp only [
      eval, state, List.drop_zero, tail]

theorem Span.fork
    (yes : Span text ps n (off+16) mid ts ds p f d)
    (no : Span text ps n (mid+5) last ts ds q g e)
    (safeY : ts.length ≤ f) (safeN : ts.length ≤ g) (size : ds.length = count+ts.length)
    (room : ps.length+ts.length < n)
    (check : testOK text off (ps.length+ts.length) (mid+5) = true)
    (jump : jmpOK text mid last = true) (rs : List ValueType) :
    Span text ps n off last (.i32 :: ts) ds [.iff 0 count p q [] rs] ts.length (max d e+1) := by
  apply Span.one
  intro ws vs fit
  cases fit with
  | @cons _ _ v vs top tail =>
    let x := low32 (ws (ps.length+ts.length))
    have gate : Runs text n off (if x = 0 then mid+5 else off+16) ws ws :=
      Runs.choose room top.clean.symm check
    by_cases c : x = 0
    · rw [ite_eq_left c] at gate
      obtain ⟨us, ys, result, keep, eq, eval, path⟩ :=
        Span.exit (no.more (Nat.le_max_right d _)) safeN size tail
      refine ⟨_, _, result, fun j l => (Holds.pop tail.length.ge j l).trans (keep j l), ?_,
        Runs.join gate path⟩
      intro α fuel m st host
      specialize eval fuel m st host
      simp only [state] at eval
      unfold x at c
      rw [← top.read, ← Nat.add_assoc, execOne.eq_def]
      simp only [state, decode, c, ne_eq, not_true_eq_false, ↓reduceIte,
        List.drop_zero, eval, eq]
    · rw [ite_eq_right c] at gate
      obtain ⟨us, ys, result, keep, eq, eval, path⟩ :=
        Span.exit (yes.more (Nat.le_max_left _ e)) safeY size tail
      refine ⟨_, _, result, fun j l => (Holds.pop tail.length.ge j l).trans (keep j l), ?_,
        Runs.join gate (Runs.join path (Runs.skip jump))⟩
      intro α fuel m st host
      specialize eval fuel m st host
      simp only [state] at eval
      unfold x at c
      rw [← top.read, ← Nat.add_assoc, execOne.eq_def]
      simp only [state, decode, c, ne_eq, not_false_eq_true, ↓reduceIte,
        List.drop_zero, eval, eq]

#print axioms Span.scope
#print axioms Span.fork

end LeanExe.X86.Native.Typed
