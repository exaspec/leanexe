module

public import DirectX86.RuntimeCorrect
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
      ∀ a b c, Computes t.code (Poly.inputs a b c) (poly a b c) := by
  obtain ⟨t, h, emitted⟩ := emitted_of_isSome (n := 3) Poly.exported
    (by decide +kernel) (by decide +kernel)
  refine ⟨t, emitted, ?_⟩
  intro a b c
  exact computes_of_pure h fun env st => compiled.poly.pure env st (a, b, c)

open Verified.Examples.Calls in
theorem Square.runtime :
    ∃ t : Tree 1, Emitted compiled.module "sq" t ∧
      ∀ x, Computes t.code (fun _ : Fin 1 => x) (sq x) := by
  obtain ⟨t, h, emitted⟩ := emitted_of_isSome (n := 1) Square.exported
    (by decide +kernel) (by decide +kernel)
  refine ⟨t, emitted, ?_⟩
  intro x
  exact computes_of_pure h fun env st => compiled.sq.pure env st x

open Verified.Examples.Calls in
theorem SumSq.runtime :
    ∃ t : Tree 2, Emitted compiled.module "sumSq" t ∧
      ∀ x y, Computes t.code (SumSq.inputs x y) (sumSq x y) := by
  obtain ⟨t, h, emitted⟩ := emitted_of_isSome (n := 2) SumSq.exported
    (by decide +kernel) (by decide +kernel)
  refine ⟨t, emitted, ?_⟩
  intro x y
  exact computes_of_pure h fun env st => compiled.sumSq.pure env st (x, y)

open Verified.Examples.Select in
theorem Clamp.runtime :
    ∃ t : Tree 3, Emitted compiled.module "clamp" t ∧
      ∀ x lo hi, Computes t.code (Clamp.inputs x lo hi) (clamp x lo hi) := by
  obtain ⟨t, h, emitted⟩ := emitted_of_isSome (n := 3) Clamp.exported
    (by decide +kernel) (by decide +kernel)
  refine ⟨t, emitted, ?_⟩
  intro x lo hi
  exact computes_of_pure h fun env st => compiled.clamp.pure env st (x, lo, hi)

#print axioms Poly.runtime
#print axioms Square.runtime
#print axioms SumSq.runtime
#print axioms Clamp.runtime

end LeanExe.X86
