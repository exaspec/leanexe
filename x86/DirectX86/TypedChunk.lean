module

public import DirectX86.TypedCheck

/-! Re-enter the word-stack call and loop rules after a typed interval.
Every older word, including an argument to a later call, is represented
by its actual i64 source value at the boundary. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

theorem wordArgs (k : Nat) (ws : Words) :
    params (List.replicate k .i64) ws = arguments k ws := by
  simp [params, arguments, List.getElem?_replicate]
  intro i hi
  simp [hi, decode]

theorem wordStack (k h : Nat) (ws : Words) :
    Fits ws k (List.replicate h .i64) (Linear.values k ws h) := by
  induction h with
  | zero => exact .nil
  | succ h ih =>
    rw [List.replicate_succ, Linear.values]
    refine .cons ?_ ih
    rw [List.length_replicate]
    exact .i64 _

theorem wordValues {ws : Words} {k h : Nat} {vs : List Value}
    (fit : Fits ws k (List.replicate h .i64) vs) :
    vs = Linear.values k ws h := by
  induction h generalizing vs with
  | zero => cases fit; rfl
  | succ h ih =>
    rw [List.replicate_succ] at fit
    cases fit with
    | cons top tail =>
      rw [← top.read, List.length_replicate, ih tail]
      rfl

def chunk (text : List Byte) (k n off h : Nat) (p : Program) :
    Option (Chunk text k n off h p) := do
  let locals := List.replicate k ValueType.i64
  let s ← series text locals n (one text locals n) p (List.replicate h .i64) off
  let height := s.out.length
  if ok : s.depth = 0 ∧ s.out = List.replicate height .i64 then
    return ⟨s.last, height, s.packed, by
      intro ws
      have fit := wordStack k h ws
      have cert : Span text locals n off s.last (List.replicate h .i64)
          (List.replicate height .i64) p s.floor 0 := by
        rw [← ok.2, ← ok.1]
        exact s.proof
      have len : locals.length = k := List.length_replicate
      rw [← len] at fit
      obtain ⟨us, vs, result, _, exec, path⟩ := cert fit
      rw [len] at result
      rw [wordValues result, len] at exec
      refine ⟨us, ?_, path⟩
      intro α fuel m st host q
      simpa only [state, Control.frame, locals, wordArgs, Nat.add_zero] using exec fuel m st host q⟩
  else none

#print axioms wordValues
#print axioms chunk

end LeanExe.X86.Native.Typed
