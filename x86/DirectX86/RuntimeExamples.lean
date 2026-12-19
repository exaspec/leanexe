module

public import DirectX86.Return
public import DirectX86.Poly
public import DirectX86.Square
public import DirectX86.SumSq
public import DirectX86.Clamp

@[expose] public section

namespace LeanExe.X86
open LeanExe.X86.Runtime

open Verified.Examples.Poly in
theorem Poly.runtime :
    ∃ t : Tree 3, Emitted compiled.module "poly" t ∧
      Native.selected compiled.module 2 3 = some t ∧
      ∀ a b c, Returns t.code (Poly.inputs a b c) (poly a b c) := by
  obtain ⟨t, h, emitted⟩ := emitted_of_isSome (n := 3) Poly.exported
    (by decide +kernel) (by decide +kernel)
  refine ⟨t, emitted, ?_, ?_⟩
  · rw [Native.selected, ite_eq_left (by decide +kernel)]
    exact h
  intro a b c
  apply returns_of_computes
  exact computes_of_pure h fun env st => compiled.poly.pure env st (a, b, c)

open Verified.Examples.Calls in
theorem Square.runtime :
    ∃ t : Tree 1, Emitted compiled.module "sq" t ∧
      Native.selected compiled.module 2 1 = some t ∧
      ∀ x, Returns t.code (fun _ : Fin 1 => x) (sq x) := by
  obtain ⟨t, h, emitted⟩ := emitted_of_isSome (n := 1) Square.exported
    (by decide +kernel) (by decide +kernel)
  refine ⟨t, emitted, ?_, ?_⟩
  · rw [Native.selected, ite_eq_left (by decide +kernel)]
    exact h
  intro x
  apply returns_of_computes
  exact computes_of_pure h fun env st => compiled.sq.pure env st x

open Verified.Examples.Calls in
theorem SumSq.runtime :
    ∃ t : Tree 2, Emitted compiled.module "sumSq" t ∧
      Native.selected compiled.module 3 2 = some t ∧
      ∀ x y, Returns t.code (SumSq.inputs x y) (sumSq x y) := by
  obtain ⟨t, h, emitted⟩ := emitted_of_isSome (n := 2) SumSq.exported
    (by decide +kernel) (by decide +kernel)
  refine ⟨t, emitted, ?_, ?_⟩
  · rw [Native.selected, ite_eq_left (by decide +kernel)]
    exact h
  intro x y
  apply returns_of_computes
  exact computes_of_pure h fun env st => compiled.sumSq.pure env st (x, y)

open Verified.Examples.Select in
theorem Clamp.runtime :
    ∃ t : Tree 3, Emitted compiled.module "clamp" t ∧
      Native.selected compiled.module 4 3 = some t ∧
      ∀ x lo hi, Returns t.code (Clamp.inputs x lo hi) (clamp x lo hi) := by
  obtain ⟨t, h, emitted⟩ := emitted_of_isSome (n := 3) Clamp.exported
    (by decide +kernel) (by decide +kernel)
  refine ⟨t, emitted, ?_, ?_⟩
  · rw [Native.selected, ite_eq_left (by decide +kernel)]
    exact h
  intro x lo hi
  apply returns_of_computes
  exact computes_of_pure h fun env st => compiled.clamp.pure env st (x, lo, hi)

#print axioms Poly.runtime
#print axioms Square.runtime
#print axioms SumSq.runtime
#print axioms Clamp.runtime

end LeanExe.X86
