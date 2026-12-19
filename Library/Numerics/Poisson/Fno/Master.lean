module

public import Library.Numerics.Poisson.Fno.Compiled
public import Library.Numerics.Poisson.Fno.Accept
public import Library.Numerics.Fourier.Fno.Master
public import Verified.Master

@[expose] public section

/-!
The master theorems of the checker's module: the export `fnoPoissonCheck` of `compiled.module`,
called from a ready store with room for its allocation bound on any arguments, returns without a
trap a report that `PoissonFnoSpec` describes, and the export `trigJets`, the Fourier layer's jets
of a trigonometric series, which give the jets of a trigonometric forcing, one that `TrigJetsSpec`
describes.  An array in the module's memory has fewer than `2^29` elements, which gives the size
premises of `fnoPoissonCheck_spec` and `trigJets_spec`.
-/

namespace Library.Numerics.Poisson.Fno

open LeanExe.Pipeline
open Library.Numerics.Fourier.Layer (TrigJetsSpec trigJets_spec)
open Library.Numerics.Fourier.Fno (size_of_borrowed size_of_borrowed_words)

theorem fnoPoissonCheck_export :
    ({ name := "fnoPoissonCheck", funcIdx := 121 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem trigJets_export :
    ({ name := "trigJets", funcIdx := 120 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `fnoPoissonCheck`, called on a mesh `xs` of `[0, L]`, the period `L`, the six
arrays of the forcing's jets, the network's kinds, widths, modes, and parameters, the boundary
values, and the tolerance, from a store with room for `compiled.fnoPoissonCheck.bound`, returns
without a trap a report that `PoissonFnoSpec` describes: status 1 exactly for invalid input, which
includes every network with an unsupported layer; with status 0 or 2, for every forcing that the
input jets enclose, the bound is at least `δ + L² ε / 8` for the reported words and bounds the
distance of the network's exact continuum prediction from every solution of the Dirichlet problem
at every point of `[0, L]`; status 0 exactly when that bound is at most the tolerance as real
numbers; and valid input within `PoissonFnoLimits` gets status 0 or 2.  Status 3 means a rejection
by the network or an interval: the codes follow the Poisson checkers, so 1 and 3 have the meanings
that `fno` and `trigJets` give to 3 and 1. -/
theorem fnoPoissonCheck_master :
    Verified.Master compiled.module compiled.tables "fnoPoissonCheck" compiled.fnoPoissonCheck.bound
      (fun _ : Array Float × Float × Array Float × Array Float × Array Float × Array Float ×
        Array Float × Array Float × Array UInt64 × Array UInt64 × Array UInt64 × Array Float ×
        Float × Float × Float => True)
      (fun p r => PoissonFnoSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree compiled.fnoPoissonCheck.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    fnoPoissonCheck_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h0, _, _, _, _, _, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _,
      _, h5, _, _, _, h6, _, _, _, hk, _, _, _, hw, _, _, _, hm, _, _, _, hP, _⟩ _ =>
      fnoPoissonCheck_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (size_of_borrowed h0)
        (size_of_borrowed_words hk) (size_of_borrowed_words hw) (size_of_borrowed_words hm)
        (size_of_borrowed hP) (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3)
        (size_of_borrowed h4) (size_of_borrowed h5) (size_of_borrowed h6)

/-- The export `trigJets` of this module, the Fourier layer's jets of a trigonometric series,
returns without a trap a vector of jets that `TrigJetsSpec` describes. -/
theorem trigJets_master :
    Verified.Master compiled.module compiled.tables "trigJets" compiled.trigJets.bound
      (fun _ : Array Float × Float × Array Float × Array Float × Array Float × Array Float => True)
      (fun p r => TrigJetsSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 r) :=
  .of_trapFree compiled.trigJets.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    trigJets_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h0, _, _, _, _, _, _, _, h1, _, _, _, h2, _, _, _, h3, h4⟩ _ =>
      trigJets_spec _ _ _ _ _ _ (by have := size_of_borrowed h0; omega)
        (by have := size_of_borrowed h1; omega) (by have := size_of_borrowed h2; omega)
        (by have := size_of_borrowed h3; omega) (by have := size_of_borrowed h4; omega)

#print axioms fnoPoissonCheck_master
#print axioms fnoPoissonCheck_spec
#print axioms trigJets_master

end Library.Numerics.Poisson.Fno
