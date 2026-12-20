module

public import Library.Numerics.Fourier.Lift.Master

@[expose] public section

/-!
The call theorems of the lifted forcing.  Each states the export's entry in the module and, as
`Verified.CallSpec`, that the export,
called from a ready store with borrowed arguments and room for its allocation bound, returns without
a trap the exact result of the Lean function and raises `top` by at most the bound, and that this
result meets the relation of the exact calculation: `ForcingJetCall`, `LiftJetCall`, or
`LiftCoeffsCall`, for every argument that the call's parameters represent, an array in the module's
memory having fewer than `2^29` elements, and for every array of fewer than `2^63` words.  These relations add to the master relations the equations of the calculation:
status 1 exactly for valid input with a failed step, the steps' results on success, and, for the
coefficients, the composition with the bridge on the program's own samples, `M₂`, and `η`.  A
program that refuses valid input at will meets the master relations and not these theorems.
-/

namespace Library.Numerics.Fourier.Lift

open LeanExe.Pipeline

/-- **The call of `forcingJet`.**  Function 113, the export `forcingJet`, returns
`forcingJet a b` within its bound of 2,832 bytes, which meets `ForcingJetSpec` and is the real part of
the spectral sum's jet with period 1 and the forcing's arrays. -/
theorem forcingJet_call :
    ({ name := "forcingJet", funcIdx := 113 } : Wasm.Export) ∈ compiled.module.exports ∧
    Verified.CallSpec compiled.module compiled.tables 113
        (fun x : Float × Float => forcingJet x.1 x.2) compiled.forcingJet.bound ∧
      ∀ a b : Float, ForcingJetCall a b (forcingJet a b) :=
  ⟨forcingJet_export, (Verified.ImplementsTables.call compiled.forcingJet.trapFree compiled.tables
      (Verified.tables_at [0, 1] (by decide) rfl)).spec (fun _ _ _ h => h)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ => rfl),
    forcingJet_exact⟩

/-- **The call of `liftJet`.**  Function 114, the export `liftJet`, returns `liftJet p a b` within
its bound, at most 9,528 bytes, which meets `LiftJetSpec`, has status 1 exactly for valid input
with a failed step (`LiftJetFails`), and with status 0 is the result of the affine map
(`liftAffine`), for every argument that the call's parameters represent and for every vector of
fewer than `2^63` words. -/
theorem liftJet_call :
    ({ name := "liftJet", funcIdx := 114 } : Wasm.Export) ∈ compiled.module.exports ∧
    Verified.CallSpec compiled.module compiled.tables 114
        (fun x : Array Float × Float × Float => liftJet x.1 x.2.1 x.2.2) compiled.liftJet.bound ∧
      (∀ (heap : Heap) (store : Wasm.Store Unit) (params : List Wasm.Value)
          (x : Array Float × Float × Float), Represent.borrowed heap store params x →
          LiftJetCall x.1 x.2.1 x.2.2 (liftJet x.1 x.2.1 x.2.2)) ∧
      ∀ (p : Array Float) (a b : Float), p.size < 2 ^ 63 → LiftJetCall p a b (liftJet p a b) :=
  ⟨liftJet_export, (Verified.ImplementsTables.call compiled.liftJet.trapFree compiled.tables
      (Verified.tables_at [0, 1] (by decide) rfl)).spec (fun _ _ _ h => h)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ => rfl),
    fun _ _ _ _ ⟨_, _, _, h1, _⟩ => liftJet_exact _ _ _ (by have := size_of_borrowed h1; omega),
    fun p a b hp => liftJet_exact p a b hp⟩

/-- **The call of `liftCoeffs`.**  Function 115, the export `liftCoeffs`, returns `liftCoeffs p N`
within its bound, at most `9824 N + 17304` bytes on valid input, which meets `LiftCoeffsSound`, has
status 1 exactly for valid input whose calculation fails (`LiftFails`), and with status 0 holds in
each channel the entries of the result of status 0 of `fftCoeffs` on the program's own inputs
(`ChannelFrom`): the lower ends of `liftJet` on the cells of the nodes `j/N`, `η` the largest
outward bound of those intervals' widths, and `M₂` the upper end of `m2I`, at least the lifting
estimate; that result meets `BridgeSpec`.  The relation holds for every argument that the call's
parameters represent and for every vector of fewer than `2^63` words. -/
theorem liftCoeffs_call :
    ({ name := "liftCoeffs", funcIdx := 115 } : Wasm.Export) ∈ compiled.module.exports ∧
    Verified.CallSpec compiled.module compiled.tables 115
        (fun x : Array Float × UInt64 => liftCoeffs x.1 x.2) compiled.liftCoeffs.bound ∧
      (∀ (heap : Heap) (store : Wasm.Store Unit) (params : List Wasm.Value)
          (x : Array Float × UInt64), Represent.borrowed heap store params x →
          LiftCoeffsCall x.1 x.2 (liftCoeffs x.1 x.2)) ∧
      ∀ (p : Array Float) (N : UInt64), p.size < 2 ^ 63 →
        LiftCoeffsCall p N (liftCoeffs p N) :=
  ⟨liftCoeffs_export, (Verified.ImplementsTables.call compiled.liftCoeffs.trapFree compiled.tables
      (Verified.tables_at [0, 1] (by decide) rfl)).spec (fun _ _ _ h => h)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ => rfl),
    fun _ _ _ _ ⟨_, _, _, h1, _⟩ => liftCoeffs_exact _ _ (by have := size_of_borrowed h1; omega),
    fun p N hp => liftCoeffs_exact p N hp⟩

/-- The module's exports have distinct names, so the export that a master theorem names is the
function of the same name in the call theorems. -/
theorem exports_nodup : (compiled.module.exports.map (·.name)).Nodup := by
  decide +kernel

#print axioms exports_nodup
#print axioms forcingJet_call
#print axioms liftJet_call
#print axioms liftCoeffs_call
#print axioms forcingJet_exact
#print axioms liftJet_exact
#print axioms liftCoeffs_exact

end Library.Numerics.Fourier.Lift
