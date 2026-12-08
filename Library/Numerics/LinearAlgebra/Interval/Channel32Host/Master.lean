module

public import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Compiled
public import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorems of the host functions' exports, `check32` and `unpack32`: the module that runs
the check and the conversion on the CPU before a launch of the kernel of `chanAffine32`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32Host

theorem check32_export :
    ({ name := "check32", funcIdx := 2 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem unpack32_export :
    ({ name := "unpack32", funcIdx := 3 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- **Master theorem of `check32`.**  The export, called from a ready store on any tensors `W`,
`b`, `lo`, `hi`, each packed eight bytes to a word with its byte count, and words `m`, `n`, `s`,
returns without a trap and without allocating, and returns true exactly when they meet
`ShapeFits`: `m < 2^29`, `n` and `s` below `2^32`, `m n`, `s n`, and `m s` below `2^29`, byte
counts of `4 m n`, `4 m`, `4 s n`, and `4 s n`, and each packed array of the words that its bytes
fill. -/
theorem check32_master :
    Verified.Master compiled.module compiled.tables "check32" (fun _ => 0)
      (fun _ : Array UInt64 × UInt64 × Array UInt64 × UInt64 × Array UInt64 × UInt64 ×
        Array UInt64 × UInt64 × UInt64 × UInt64 × UInt64 => True)
      (fun x (r : Bool) =>
        (r = true ↔ ShapeFits x.1 x.2.1.toNat x.2.2.1 x.2.2.2.1.toNat x.2.2.2.2.1
          x.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.2.1.toNat
          x.2.2.2.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.2.2.2.toNat)) :=
  .of_trapFree (.ofA compiled.check32.trapFree) nofun check32_export
    (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by
      obtain ⟨W, wB, b, bB, lo, loB, hi, hiB, m, n, s⟩ := x
      rwa [compiled.check32.bound_eq] at h)
    fun _ _ _ x hx _ => by
      obtain ⟨W, wB, b, bB, lo, loB, hi, hiB, m, n, s⟩ := x
      obtain ⟨_, _, _, ⟨_, _, h1⟩, _, _, _, _, _, _, _, ⟨_, _, h2⟩, _, _, _, _, _, _, _,
        ⟨_, _, h3⟩, _, _, _, _, _, _, _, ⟨_, _, h4⟩, _⟩ := hx
      exact check32_iff _ _ _ _ _ _ _
        (lt_trans (by simpa using h1.values.size_lt_memory32) (by norm_num))
        (lt_trans (by simpa using h2.values.size_lt_memory32) (by norm_num))
        (lt_trans (by simpa using h3.values.size_lt_memory32) (by norm_num))
        (lt_trans (by simpa using h4.values.size_lt_memory32) (by norm_num))

/-- **Master theorem of `unpack32`.**  The export, called from a ready store on a tensor `xs`
packed eight bytes to a word and a count `c`, returns without a trap, allocating at most
`8 c + 56` bytes, an array of `c` binary32 values whose element `j` is the value of bits `32 j` to
`32 j + 31` of the tensor's bytes.  The dialect stores an `Array Float32` as its length followed by
one word per element with the bits in the low half, which is the kernel's buffer; that layout is
the representation of the result, which this statement does not restate. -/
theorem unpack32_master :
    Verified.Master compiled.module compiled.tables "unpack32" (fun x => 8 * x.2.toNat + 56)
      (fun _ : Array UInt64 × UInt64 => True)
      (fun x (r : Array Float32) => r.size = x.2.toNat ∧
        ∀ j < x.2.toNat, r[j]! = Float32.ofBits (UInt32.ofNat (packedBits x.1 j))) :=
  .of_trapFree (.ofA compiled.unpack32.trapFree) nofun unpack32_export
    (fun x _ _ _ h => h.mono (by
      obtain ⟨xs, c⟩ := x
      rw [compiled.unpack32.bound_eq, Verified.blockCost_eq]))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (by
      obtain ⟨xs, c⟩ := x
      rw [compiled.unpack32.bound_eq, Verified.blockCost_eq]) _))
    fun _ _ _ x _ _ => ⟨unpack32_size x.1 x.2, fun _ hj => unpack32_get x.1 x.2 hj⟩

#print axioms check32_master
#print axioms unpack32_master

end Library.Numerics.LinearAlgebra.Interval.Channel32Host
