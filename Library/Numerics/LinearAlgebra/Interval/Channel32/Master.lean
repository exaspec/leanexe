module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Compiled
public import Library.Numerics.LinearAlgebra.Interval.Channel32.Sound
public import Verified.Master

@[expose] public section

/-!
The master theorem of the WebAssembly export `chanAffine32`: the same function as the PTX
kernel, so that the CPU and the GPU run one verified order of operations.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

theorem chanAffine32_export :
    ({ name := "chanAffine32", funcIdx := 2 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- **Master theorem of `chanAffine32`.**  The export, called from a ready store on any arrays `W`,
`b`, `lo`, `hi` of binary32 words and words `m`, `n`, `s`, `t`, returns without a trap, allocating
at most `8 t + 56` bytes, `t` words that meet `Meets`: output `e` is a rejection word exactly when
the checks of row `e / s` and box `e % s` fail, and every accepted output `i s + k` holds finite
binary32 ends that lie at or beyond the exact ends of coordinate `i` of `W z + b` over box `k`,
contain that coordinate for every `z` of the box, and lie within
`(n + 4) (Sᵢₖ + |bᵢ| + 2^-125) 2^-22` of the exact ends. -/
theorem chanAffine32_master :
    Verified.Master compiled.module compiled.tables "chanAffine32"
      (fun x => 8 * x.2.2.2.2.2.2.2.toNat + 56)
      (fun _ : Array Float32 × Array Float32 × Array Float32 × Array Float32 × UInt64 × UInt64 ×
        UInt64 × UInt64 => True)
      (fun x (r : Array UInt64) =>
        Meets x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.1.toNat
          x.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.toNat r) :=
  .of_trapFree (.ofA compiled.chanAffine32.trapFree) nofun chanAffine32_export
    (fun x _ _ _ h => h.mono (by
      obtain ⟨W, b, lo, hi, m, n, s, t⟩ := x
      rw [compiled.chanAffine32.bound_eq, Verified.blockCost_eq]))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (by
      obtain ⟨W, b, lo, hi, m, n, s, t⟩ := x
      rw [compiled.chanAffine32.bound_eq, Verified.blockCost_eq]) _))
    fun _ _ _ x _ _ =>
      chanAffine32_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2

#print axioms chanAffine32_master

end Library.Numerics.LinearAlgebra.Interval.Channel32
