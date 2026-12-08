module

public import Library.Numerics.Interval.Jets.Compiled
public import Library.Numerics.Interval.Jets.Proof
public import Library.Numerics.Interval.Jets.AffineProof
public import Library.Numerics.Interval.Jets.TanhProof
public import Library.Numerics.Interval.Jets.LayerProof
public import Library.Numerics.Interval.Jets.SharpSound
public import Verified.Master

@[expose] public section

/-!
The master theorems of the jet family: each export of `compiled.module`, called from a ready store
on any arguments, returns without a trap a result that the relations of `Spec.lean`,
`LayerSpec.lean`, and `SharpSpec.lean` describe.  An
array argument in memory has fewer than `2^29` elements, which gives the size premises of
`jetAffine_sound`.
-/

namespace Library.Numerics.Interval.Jets

open LeanExe.Pipeline Library.Numerics.Interval

theorem jetConst_export :
    ({ name := "jetConst", funcIdx := 20 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem jetAdd_export :
    ({ name := "jetAdd", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem jetMul_export :
    ({ name := "jetMul", funcIdx := 24 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem jetAffine_export :
    ({ name := "jetAffine", funcIdx := 34 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem jetTanh_export :
    ({ name := "jetTanh", funcIdx := 51 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem jetTanhSharp_export :
    ({ name := "jetTanhSharp", funcIdx := 68 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem jetTanhVec_export :
    ({ name := "jetTanhVec", funcIdx := 56 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem jetLayer_export :
    ({ name := "jetLayer", funcIdx := 57 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

/-- The export `jetConst`, called on a float `c`, returns a jet that has status 3 in every interval
exactly for a nonfinite `c`, is accepted exactly for a finite `c`, and then holds the point
intervals of `c`, 0, and 0 and encloses the constant `c` on every cell (`JetConstSpec`). -/
theorem jetConst_master :
    Verified.Master compiled.module compiled.tables "jetConst" compiled.jetConst.bound
      (fun _ : Float => True) (fun c r => JetConstSpec c r) :=
  .of_trapFree (.ofA compiled.jetConst.trapFree) nofun jetConst_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ c _ _ => jetConst_sound c

#print axioms jetConst_master

/-- The export `jetAdd`, called on jets `A` and `B`, returns a jet that `JetAddSpec` describes:
status 3 in every interval exactly for a malformed operand; an accepted result has valid operands,
encloses `f + g` on every cell on which `A` encloses `f` and `B` encloses `g`, and lies within
`(mag + mag) / 2^51 + 2^-1074` of the exact sums; valid operands of magnitude at most `2^888` give
an accepted result. -/
theorem jetAdd_master :
    Verified.Master compiled.module compiled.tables "jetAdd" compiled.jetAdd.bound
      (fun _ : Jet2 × Jet2 => True) (fun p r => JetAddSpec p.1 p.2 r) :=
  .of_trapFree (.ofA compiled.jetAdd.trapFree) nofun jetAdd_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ p _ _ => jetAdd_sound p.1 p.2

#print axioms jetAdd_master

/-- The export `jetMul`, called on jets `A` and `B`, returns a jet that `JetMulSpec` describes:
status 3 in every interval exactly for a malformed operand; an accepted result has valid operands,
encloses `f g` with the product rules on every cell on which `A` encloses `f` and `B` encloses `g`,
and each interval lies within the stated distance of the exact interval arithmetic of the rule;
valid operands of magnitude at most `2^200` give an accepted result. -/
theorem jetMul_master :
    Verified.Master compiled.module compiled.tables "jetMul" compiled.jetMul.bound
      (fun _ : Jet2 × Jet2 => True) (fun p r => JetMulSpec p.1 p.2 r) :=
  .of_trapFree (.ofA compiled.jetMul.trapFree) nofun jetMul_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ p _ _ => jetMul_sound p.1 p.2

#print axioms jetMul_master

/-- The export `jetAffine`, called on arrays `W`, `b`, the six arrays of the boxes of the values
and the two derivatives of `n` jets, and words `m` and `n`, returns a vector of jets that
`JetAffineSpec` describes: status 3 exactly for input that the validity predicates of the interval
affine maps reject; for status 0, six arrays of `m` finite ends that enclose `t ↦ W z(t) + b` and
its two derivatives on every cell on which the input boxes enclose `z`, within the distances of
those maps; status 0 for valid input of moderate magnitude. -/
theorem jetAffine_master :
    Verified.Master compiled.module compiled.tables "jetAffine" compiled.jetAffine.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × Array Float ×
        Array Float × Array Float × UInt64 × UInt64 => True)
      (fun p r => JetAffineSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1.toNat p.2.2.2.2.2.2.2.2.2.toNat r) :=
  .of_trapFree (.ofA compiled.jetAffine.trapFree) nofun jetAffine_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _, _, h5, _, _, _, h6,
      _, _, _, h7, _, _, _, h8, _⟩ _ =>
      jetAffine_sound (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3)
        (size_of_borrowed h4) (size_of_borrowed h5) (size_of_borrowed h6) (size_of_borrowed h7)
        (size_of_borrowed h8)

#print axioms jetAffine_master

/-- The export `jetTanh`, called on a jet `Z`, returns a jet that `JetTanhSpec` describes: status 3
in every interval exactly for an invalid operand; an accepted result has a valid operand, encloses
`t ↦ tanh (z t)` with `y' = (1 - y²) z'` and `y'' = (1 - y²)(z'' - 2 y z'²)` on every cell on which
`Z` encloses `z`, and has a value interval within `[-1, 1]`; a valid operand of magnitude at most
`2^200` gives an accepted result. -/
theorem jetTanh_master :
    Verified.Master compiled.module compiled.tables "jetTanh" compiled.jetTanh.bound
      (fun _ : Jet2 => True) (fun Z r => JetTanhSpec Z r) :=
  .of_trapFree (.ofA compiled.jetTanh.trapFree) nofun jetTanh_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ Z _ _ => jetTanh_sound Z

#print axioms jetTanh_master

/-- The export `jetTanhVec`, called on the six arrays of the boxes of the values and the two
derivatives of `n` jets and the word `n`, returns a vector of jets that `JetTanhVecSpec` describes:
status 3 exactly for boxes that do not hold `n` finite intervals in order; for status 0, six arrays
of `n` finite ends, values within `[-1, 1]`, that enclose `t ↦ tanh (z t)` coordinate by coordinate
on every cell on which the input boxes enclose `z`; status 0 for valid input of magnitude at most
`2^200`. -/
theorem jetTanhVec_master :
    Verified.Master compiled.module compiled.tables "jetTanhVec" compiled.jetTanhVec.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × Array Float ×
        UInt64 => True)
      (fun p r => JetTanhVecSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.toNat r) :=
  .of_trapFree (.ofA compiled.jetTanhVec.trapFree) nofun jetTanhVec_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _, _, h5, _, _, _, h6,
      _⟩ _ =>
      jetTanhVec_sound ((size_of_borrowed h1).trans (by norm_num))
        ((size_of_borrowed h2).trans (by norm_num)) ((size_of_borrowed h3).trans (by norm_num))
        ((size_of_borrowed h4).trans (by norm_num)) ((size_of_borrowed h5).trans (by norm_num))
        ((size_of_borrowed h6).trans (by norm_num))

#print axioms jetTanhVec_master

/-- **The jet layer.**  The export `jetLayer`, called on arrays `W`, `b`, the six arrays of the
boxes of the values and the two derivatives of `n` jets, and words `m` and `n`, returns a vector
of jets that `JetLayerSpec` describes: status 3 exactly for input that the validity predicates of
the interval affine maps reject; for status 0, six arrays of `m` finite ends, values within
`[-1, 1]`, that enclose `t ↦ tanh (W z(t) + b)` with its first and second derivatives coordinate
by coordinate on every cell on which the input boxes enclose `z`; status 0 for valid input whose
rows have magnitudes at most `2^199`. -/
theorem jetLayer_master :
    Verified.Master compiled.module compiled.tables "jetLayer" compiled.jetLayer.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × Array Float ×
        Array Float × Array Float × UInt64 × UInt64 => True)
      (fun p r => JetLayerSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1.toNat p.2.2.2.2.2.2.2.2.2.toNat r) :=
  .of_trapFree (.ofA compiled.jetLayer.trapFree) nofun jetLayer_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _, _, h5, _, _, _, h6,
      _, _, _, h7, _, _, _, h8, _⟩ _ =>
      jetLayer_sound (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3)
        (size_of_borrowed h4) (size_of_borrowed h5) (size_of_borrowed h6) (size_of_borrowed h7)
        (size_of_borrowed h8)

#print axioms jetLayer_master

/-- **The tanh jet with sharp factors.**  The export `jetTanhSharp`, called on a jet `Z`, returns a
jet that `JetTanhSharpSpec` describes: status 3 in every interval exactly for an invalid operand; an
accepted result has a valid operand, encloses `t ↦ tanh (z t)` with its two derivatives on every
cell on which `Z` encloses `z`, has a value interval within `[-1, 1]` and at most `2^-47` beyond
`[tanh l, tanh u]`, and derivative intervals at most `E₁` and `E₂` beyond values of
`slopeOf t · z'` and `curvOf t₁ · z'² + slopeOf t₂ · z''` over the value interval and the operand's
derivative intervals, and each end of its second derivative at least as tight as the corresponding
end of `jetTanh`'s when that one is accepted; a valid operand whose derivative intervals have
magnitude at most `2^200` gives an accepted result. -/
theorem jetTanhSharp_master :
    Verified.Master compiled.module compiled.tables "jetTanhSharp" compiled.jetTanhSharp.bound
      (fun _ : Jet2 => True) (fun Z r => JetTanhSharpSpec Z r) :=
  .of_trapFree (.ofA compiled.jetTanhSharp.trapFree) nofun jetTanhSharp_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ Z _ _ => jetTanhSharp_sound Z

#print axioms jetTanhSharp_master

end Library.Numerics.Interval.Jets
