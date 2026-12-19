module

public import Library.Numerics.Fourier.Lift.Compiled
public import Library.Numerics.Fourier.Lift.CoeffProof
public import Library.Numerics.Fourier.Lift.Bound
public import Verified.Master

@[expose] public section

/-!
The master theorems of the lifted forcing.  The exports `forcingJet`, `liftJet`, and `liftCoeffs`
of `compiled.module`, called from a ready store on any arguments, return without a trap the results
that `ForcingJetSpec`, `LiftJetSpec`, and `LiftCoeffsSpec` describe, within their allocation bounds,
from every store with room for the bound: 2,832 bytes for `forcingJet` (`forcingJet_bound`), at
most 9,528 for `liftJet` (`liftJet_bound_le`), and at most `9824 N + 17304` for `liftCoeffs` on
valid input (`liftCoeffs_bound_le`), which `liftCoeffs_room` shows available under the module's cap
of 65,535 pages whenever `top` lies at most 3 GiB into memory.  An array in the module's memory has
fewer than `2^29` elements, which gives the size conditions of the Lean theorems.

The relations name no definition of the program, as the module documentation of `Verified.Master`
describes.  The call theorems of `Call.lean` state the exact results of the Lean functions with the
equations of the calculation, the characterizations of status 1, and the bridge's inputs.
-/

namespace Library.Numerics.Fourier.Lift

open LeanExe.Pipeline

theorem forcingJet_export :
    ({ name := "forcingJet", funcIdx := 113 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem liftJet_export :
    ({ name := "liftJet", funcIdx := 114 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem liftCoeffs_export :
    ({ name := "liftCoeffs", funcIdx := 115 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

/-- **The export `forcingJet`.**  Called from a ready store on any cell `[a, b]`, it returns without
a trap a jet that `ForcingJetSpec` describes: status 3 in every interval exactly for a cell that is
not finite with `a ≤ b`, 0 or 1 otherwise; when accepted, intervals that contain
`a(x) = sin 2πx + cos(4πx)/2`, `a'(x)`, and `a''(x)` at every point of the cell, the jet of the
forcing on the cell in the sense of `JetOn`. -/
theorem forcingJet_master :
    Verified.Master compiled.module compiled.tables "forcingJet" compiled.forcingJet.bound
      (fun _ : Float × Float => True) (fun x r => ForcingJetSpec x.1 x.2 r) :=
  .of_trapFree compiled.forcingJet.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    forcingJet_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ _ _ => forcingJet_spec _ _

/-- **The export `liftJet`.**  Called from a ready store on a parameter vector `p` and a cell
`[a, b]`, it returns without a trap the jets of the 4 channels that `LiftJetSpec` describes: status
3 exactly for fewer than 52 words, a nonfinite word among the first 52, or a cell that is not finite
with `a ≤ b`; status 0 or 1 otherwise; empty arrays unless 0; with status 0, six arrays of 4 finite
ordered ends that enclose, on the cell, each channel
`p[48 + c] + Σⱼ p[16 + 8c + j] tanh(p[j] a(x) + p[8 + j])` of the words' exact values with its first
and second derivatives. -/
theorem liftJet_master :
    Verified.Master compiled.module compiled.tables "liftJet" compiled.liftJet.bound
      (fun _ : Array Float × Float × Float => True) (fun x r => LiftJetSpec x.1 x.2.1 x.2.2 r) :=
  .of_trapFree compiled.liftJet.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    liftJet_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _⟩ _ =>
      liftJet_spec _ _ _ (by have := size_of_borrowed h1; omega)

/-- **The export `liftCoeffs`.**  Called from a ready store on a parameter vector `p` and a count
`N`, it returns without a trap the coefficients that `LiftCoeffsSpec` describes: status 3 exactly
for fewer than 52 words, a nonfinite word among the first 52, or `N` other than a power of two from
32 to 65,536; status 0 or 1 otherwise; empty arrays unless 0; with status 0, four arrays of 132
finite ordered ends whose entry `33 c + i` contains the real and imaginary parts of the Fourier
coefficient `ẑ_(i-16) = ∫₀¹ z(s) e^(-2πi(i-16)s) ds` of channel `c` of the lifted field of the words'
exact values, and each channel's 33 entries are those of a result of status 0 that meets the
bridge's `BridgeSpec` for `2N` samples within `η` of the channel at the nodes `j/N` and an estimate
`M₂` at least the lifting estimate.  `liftCoeffs_call` states the exact result. -/
theorem liftCoeffs_master :
    Verified.Master compiled.module compiled.tables "liftCoeffs" compiled.liftCoeffs.bound
      (fun _ : Array Float × UInt64 => True) (fun x r => LiftCoeffsSpec x.1 x.2 r) :=
  .of_trapFree compiled.liftCoeffs.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    liftCoeffs_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _⟩ _ =>
      liftCoeffs_spec _ _ (by have := size_of_borrowed h1; omega)

#print axioms forcingJet_master
#print axioms liftJet_master
#print axioms liftCoeffs_master
#print axioms forcingJet_spec
#print axioms liftJet_spec
#print axioms liftCoeffs_spec
#print axioms liftJet_channel
#print axioms liftCoeffs_status_one
#print axioms liftCoeffs_invalid
#print axioms liftCoeffs_failed
#print axioms liftCoeffs_result
#print axioms channelFrom_holds
#print axioms channel_validBridge
#print axioms channel_validBridge_32
#print axioms field_admissible
#print axioms forcing_modes
#print axioms forcing_eq
#print axioms forcingJet_bound
#print axioms liftJet_bound_le
#print axioms liftCoeffs_bound_le
#print axioms liftCoeffs_bound_invalid
#print axioms liftCoeffs_room

end Library.Numerics.Fourier.Lift
