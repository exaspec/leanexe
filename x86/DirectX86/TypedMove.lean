module

public import DirectX86.TypedSequence

/-! Check the slot copy for a zero- or one-value label, retaining its enclosing stack. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {ws us : Words} {vs ys : List Value} {lim : Depth}
    {t : ValueType} {ls : List Mark} {pcs : List Nat} {floor stop last pc : Nat}

theorem Fits.drop {k : Nat} (fit : Fits ws k ts vs) (i : Nat) :
    Fits ws k (ts.drop i) (vs.drop i) := by
  induction i generalizing ts vs with
  | zero => simpa using fit
  | succ i ih =>
    cases fit with
    | nil => simp; exact .nil
    | cons _ tail => exact ih tail

structure Relocate (ps ts : List ValueType) (l : Mark) where
  move : Move
  params : ∀ ws, Typed.params ps (move.apply ws) = Typed.params ps ws
  stack : ∀ {ws vs}, Fits ws ps.length ts vs →
    Fits (move.apply ws) ps.length (l.carried ++ l.saved)
      (vs.take l.carried.length ++ vs.drop (vs.length-l.saved.length))

theorem Fits.saved (fit : Fits ws ps.length ts vs)
    (ok : ts.drop (ts.length-ds.length) = ds) :
    Fits ws ps.length ds (vs.drop (vs.length-ds.length)) := by
  rw [fit.length]
  simpa only [ok] using fit.drop (ts.length-ds.length)

def relocateOne (ps : List ValueType) (t : ValueType) (ts ds : List ValueType)
    (ok : ts.drop (ts.length-ds.length) = ds) (bound : ds.length ≤ ts.length) :
    Relocate ps (t :: ts) ⟨ds, [t]⟩ :=
  if eq : ts.length = ds.length then
    ⟨.stay, fun _ => rfl, by
      intro ws vs fit
      cases fit with
      | @cons _ _ v xs top tail =>
        have same : ts = ds := by simpa [eq] using ok
        subst ds
        simp only [List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons,
          List.take_zero, List.cons_append, List.nil_append, tail.length, Nat.add_sub_cancel_left,
          List.drop_succ_cons, List.drop_zero, Move.apply]
        exact .cons top tail⟩
  else
    ⟨.copy (ps.length+ts.length) (ps.length+ds.length),
      fun _ => params_keep (Nat.le_add_right _ _), by
      intro ws vs fit
      cases fit with
      | @cons _ _ v xs top tail =>
        have len : (v :: xs).length - ds.length = xs.length-ds.length+1 := by
          rw [List.length_cons, tail.length]; omega
        simp only [List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons,
          List.take_zero, List.cons_append, List.nil_append] at len ⊢
        rw [len, List.drop_succ_cons]
        exact (tail.saved ok).push top⟩

def relocate (ps ts : List ValueType) (l : Mark) : Option (Relocate ps ts l) :=
  match l, ts with
  | ⟨ds, []⟩, ts =>
    if ok : ts.drop (ts.length-ds.length) = ds then
      some ⟨.stay, fun _ => rfl, fun fit => fit.saved ok⟩
    else none
  | ⟨ds, [t]⟩, v :: rest =>
    if ok : v = t ∧ rest.drop (rest.length-ds.length) = ds ∧ ds.length ≤ rest.length then
      some (ok.1.symm ▸ relocateOne ps t rest ds ok.2.1 ok.2.2)
    else none
  | _, _ => none

#print axioms Fits.drop
#print axioms relocate

end LeanExe.X86.Native.Typed
