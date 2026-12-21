module

public import DirectX86.Defined
public import DirectX86.StateCalls

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.StateModule
open Execution Dispatch Native Wasm.SmallStep

variable {α : Type} {im : Native.Image} {X : Setting} {s : Site} {st : Wasm.Store α}
    {x : Machine} {h : Host α} {old delta : UInt64} {rest : List Wasm.Value} {err add : Nat}

theorem Entries.trap_correct (e : Entries im err add) (stable : h.stable X)
    (start : Start sample im X s h 15 (counter st old rest) [] x)
    (rip : x.a.rip = pc s.code err)
    (reserve : Reserved sample im s h.env 15 (counter st old rest) []) :
    CorrectAt sample im X s h x 15 (counter st old rest) [] := by
  have path := trap_steps h.env st old rest im (Nat.le_refl _)
  refine CorrectAt.singleFrame path.1 path.2 (out := .trapped .unreachable) rfl ?_ ?_ ?_
  · intro fuel
    cases fuel with
    | zero =>
      left
      rw [Control.run_def (f := StateModule.trap) (by rfl) trap_decl]
      simp only [Control.finish, Control.inputs, StateModule.trap, Wasm.exec, Wasm.execOne.eq_def]
    | succ k => exact .inr (trap_run k h.env st old rest)
  · intro enough
    have space := reserve.entry path.1 enough
    rw [e.trapCharge] at enough space
    exact (e.trap stable start rip enough space).silent.mono fun _ ret => ⟨1, rfl, ret.1⟩
  · intro short
    rw [e.trapCharge] at short
    exact e.reject start rip short

theorem Entries.touch_correct (e : Entries im err add) (stable : h.stable X)
    (start : Start sample im X s h 6 (counter st old rest) [.i64 delta] x)
    (rip : x.a.rip = pc s.code add)
    (reserve : Reserved sample im s h.env 6 (counter st old rest) [.i64 delta]) :
    CorrectAt sample im X s h x 6 (counter st old rest) [.i64 delta] := by
  have path := touch_steps h.env st old rest im delta (Nat.le_refl _)
  refine CorrectAt.singleFrame path.1 path.2 (out := .done [.i64 (delta+old)]) rfl ?_ ?_ ?_
  · intro fuel
    cases fuel with
    | zero =>
      left
      rw [Control.run_def (f := StateModule.touch) (by rfl) touch_decl]
      simp only [Control.finish, Control.inputs, StateModule.touch, Wasm.exec, Wasm.execOne.eq_def]
    | succ k => exact .inr (touch_run k h.env st old rest delta)
  · intro enough
    have space := reserve.entry path.1 enough
    rw [e.touchCharge] at enough space
    exact (e.touch stable start rip enough space).silent
  · intro short
    exact stack_failure (i := 3) (x := x) e.built touch_decl (start.atEntry e.touchAt rip)
      start.2.1 start.2.2.1 short

theorem counter_form (shape : Shape sample st) : ∃ v vs, counter st v vs = st := by
  have tys : typed st.globals.globals [.i64, .i32, .i32] := shape.types
  cases eq : st.globals.globals with
  | nil => rw [eq] at tys; contradiction
  | cons v vs =>
    rw [eq] at tys
    have ty : hasType v .i64 := (show hasType v .i64 ∧ typed vs [.i32, .i32] from tys).1
    cases v <;> try contradiction
    case i64 n =>
      refine ⟨n, vs, ?_⟩
      unfold counter
      rw [← eq]

theorem Entries.correct {i : Nat} {args : List Wasm.Value}
    (e : Entries im err add) (stable : h.stable X)
    (start : Start sample im X s h i st args x)
    (rip : ∃ off, im.entries[i]? = some off ∧ x.a.rip = pc s.code off)
    (which : i = 15 ∨ i = 6) (reserve : Reserved sample im s h.env i st args) :
    CorrectAt sample im X s h x i st args := by
  obtain ⟨v, vs, eq⟩ := counter_form start.1.data.toShape
  rw [← eq] at start reserve ⊢
  obtain ⟨off, entry, pcAt⟩ := rip
  obtain ⟨t, typedFn, tys, _⟩ := start.1.fits
  rcases which with rfl | rfl
  · have := Option.some.inj (entry.symm.trans e.trapAt)
    subst off
    change some (Wasm.FuncType.mk [] []) = some t at typedFn
    cases typedFn
    have := tys.length
    cases args with
    | nil => exact e.trap_correct stable start pcAt reserve
    | cons => contradiction
  · have := Option.some.inj (entry.symm.trans e.touchAt)
    subst off
    change some (Wasm.FuncType.mk [.i64] [.i64]) = some t at typedFn
    cases typedFn
    cases args with
    | nil => contradiction
    | cons arg tail =>
      change hasType arg .i64 ∧ typed tail [] at tys
      have len := tys.2.length
      have nil : tail = [] := List.eq_nil_of_length_eq_zero len
      subst tail
      have ty := tys.1
      cases arg <;> try contradiction
      exact e.touch_correct stable start pcAt reserve

theorem Entries.definitions (e : Entries im err add) :
    DefinedCorrect sample im 12 StateModule.trap ∧ DefinedCorrect sample im 3 StateModule.touch := by
  constructor
  · apply defined_of_correctAt trap_decl
    intro α h X s x st args _ stable _ start rip
    exact e.correct stable start rip (.inl rfl)
  · apply defined_of_correctAt touch_decl
    intro α h X s x st args _ stable _ start rip
    exact e.correct stable start rip (.inr rfl)

#print axioms Entries.definitions
#print axioms Entries.correct
#print axioms Entries.trap_correct
#print axioms Entries.touch_correct

end LeanExe.X86.StateModule
