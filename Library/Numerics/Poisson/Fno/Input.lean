module

public import Library.Numerics.Poisson.Fno.Accept
public import Library.Numerics.Fourier.Layer.Input

@[expose] public section

/-!
The checker on a trigonometric forcing.  `trigJets` encloses every series `trigSeries L K ζ` with
coefficients `ζ` in its boxes on every cell, so its jets describe the forcings
`a = trigSeries L K ζ` by a theorem, the Fourier layer's `trigJets_spec`.  `trig_certificate`
composes it with `fnoPoissonCheck_spec`: an accepted check of those jets bounds the distance of the
network's prediction for every such forcing from every solution of the problem.
-/

namespace Library.Numerics.Poisson.Fno

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Fourier.Spectral (CoeffIn)
open Library.Numerics.Fourier.Layer (trigJets trigJets_spec trigSeries)
open Library.Numerics.Fourier.Fno (FieldJets)

/-- **A trigonometric forcing, from the relations.**  For any vector of jets `q` that meets the
Fourier layer's `TrigJetsSpec` with status 0 and any report `r` that meets `PoissonFnoSpec` for its
jets with status 0 or 2, such as the results of the exports `trigJets` and `fnoPoissonCheck` under
their master theorems: status 0 means a bound at most the tolerance, and for every coefficient
vector `ζ` in the boxes, every forcing `a` equal to `trigSeries L K ζ`, and every solution `u` of
`-u'' = a` on `(0, L)` with `u(0) = g₀` and `u(L) = g₁`, the network's prediction for `a` lies
within the bound of `u` at every point of `[0, L]`.  The reals `Lr`, `g0r`, `g1r`, and `tolr` are
the words' values. -/
theorem certificate_of_specs {xs : Array Float} {L : Float} {crl crh cil cih : Array Float}
    {kinds widths modes : Array UInt64} {P : Array Float} {g₀ g₁ tol : Float}
    {q : Library.Numerics.Interval.Jets.JetVec} {r : Library.Numerics.Poisson.Checker.Report}
    {Lr g0r g1r tolr : ℝ} (hL : value L.toBits = Lr) (h0 : value g₀.toBits = g0r)
    (h1 : value g₁.toBits = g1r) (ht : value tol.toBits = tolr)
    (hT : Library.Numerics.Fourier.Layer.TrigJetsSpec xs L crl crh cil cih q) (hq : q.status = 0)
    (hR : PoissonFnoSpec xs L q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi kinds widths modes P g₀ g₁
      tol r)
    (hs : r.status = 0 ∨ r.status = 2) :
    (r.status = 0 → value r.bound.toBits ≤ tolr) ∧
    ∀ ζ : ℤ → ℂ, CoeffIn crl crh cil cih (crl.size / 2) ζ →
      ∀ a : ℝ → ℝ, (∀ x, a x = trigSeries Lr (crl.size / 2) ζ x) →
      ∀ u, Solves Lr a g0r g1r u → ∀ t ∈ Icc 0 Lr,
        |prediction P kinds widths modes L (fun _ => a) t - u t| ≤ value r.bound.toBits := by
  subst hL h0 h1 ht
  obtain ⟨-, -, -, hacc⟩ := hT
  obtain ⟨-, hsz, hin⟩ := hacc hq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsz
  obtain ⟨s1, -⟩ := hsz
  obtain ⟨-, -, hsound, htol, -, -⟩ := hR
  obtain ⟨-, -, -, -, -, hfam⟩ := hsound hs
  refine ⟨htol, fun ζ hζ a ha u hu t ht => ?_⟩
  have hfield : FieldJets xs (xs.size - 1) 1 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi
      (fun _ => a) := by
    intro c hc i hi
    obtain rfl : c = 0 := by omega
    rw [zero_mul, zero_add, funext ha]
    exact hin ζ hζ i (by rw [s1]; exact hi)
  exact (hfam _ hfield).2.2.2.2 u hu t ht

/-- **A trigonometric forcing.**  `certificate_of_specs` for the Lean functions `trigJets` and
`fnoPoissonCheck`: when `trigJets` accepts the coefficient boxes on a mesh of `[0, L]` and the
checker reports status 0 or 2 for its jets, status 0 means a bound at most the tolerance, and the
prediction for every trigonometric forcing in the boxes lies within the bound of every solution on
`[0, L]`. -/
theorem trig_certificate {xs : Array Float} {L : Float} {crl crh cil cih : Array Float}
    {kinds widths modes : Array UInt64} {P : Array Float} {g₀ g₁ tol : Float}
    {Lr g0r g1r tolr : ℝ} (hL : value L.toBits = Lr) (h0 : value g₀.toBits = g0r)
    (h1 : value g₁.toBits = g1r) (ht : value tol.toBits = tolr) (hx : xs.size < 2 ^ 29)
    (hk : kinds.size < 2 ^ 29) (hw : widths.size < 2 ^ 29) (hm : modes.size < 2 ^ 29)
    (hP : P.size < 2 ^ 29) (hc1 : crl.size ≤ 2 ^ 53) (hc2 : crh.size < 2 ^ 64)
    (hc3 : cil.size < 2 ^ 64) (hc4 : cih.size < 2 ^ 64)
    (hq : (trigJets xs L crl crh cil cih).status = 0)
    (hs : (fnoPoissonCheck xs L (trigJets xs L crl crh cil cih).vlo
        (trigJets xs L crl crh cil cih).vhi (trigJets xs L crl crh cil cih).d1lo
        (trigJets xs L crl crh cil cih).d1hi (trigJets xs L crl crh cil cih).d2lo
        (trigJets xs L crl crh cil cih).d2hi kinds widths modes P g₀ g₁ tol).status = 0 ∨
      (fnoPoissonCheck xs L (trigJets xs L crl crh cil cih).vlo
        (trigJets xs L crl crh cil cih).vhi (trigJets xs L crl crh cil cih).d1lo
        (trigJets xs L crl crh cil cih).d1hi (trigJets xs L crl crh cil cih).d2lo
        (trigJets xs L crl crh cil cih).d2hi kinds widths modes P g₀ g₁ tol).status = 2) :
    ((fnoPoissonCheck xs L (trigJets xs L crl crh cil cih).vlo
        (trigJets xs L crl crh cil cih).vhi (trigJets xs L crl crh cil cih).d1lo
        (trigJets xs L crl crh cil cih).d1hi (trigJets xs L crl crh cil cih).d2lo
        (trigJets xs L crl crh cil cih).d2hi kinds widths modes P g₀ g₁ tol).status = 0 →
      value (fnoPoissonCheck xs L (trigJets xs L crl crh cil cih).vlo
        (trigJets xs L crl crh cil cih).vhi (trigJets xs L crl crh cil cih).d1lo
        (trigJets xs L crl crh cil cih).d1hi (trigJets xs L crl crh cil cih).d2lo
        (trigJets xs L crl crh cil cih).d2hi kinds widths modes P g₀ g₁ tol).bound.toBits ≤
        tolr) ∧
    ∀ ζ : ℤ → ℂ, CoeffIn crl crh cil cih (crl.size / 2) ζ →
      ∀ a : ℝ → ℝ, (∀ x, a x = trigSeries Lr (crl.size / 2) ζ x) →
      ∀ u, Solves Lr a g0r g1r u → ∀ t ∈ Icc 0 Lr,
        |prediction P kinds widths modes L (fun _ => a) t - u t| ≤
          value (fnoPoissonCheck xs L (trigJets xs L crl crh cil cih).vlo
            (trigJets xs L crl crh cil cih).vhi (trigJets xs L crl crh cil cih).d1lo
            (trigJets xs L crl crh cil cih).d1hi (trigJets xs L crl crh cil cih).d2lo
            (trigJets xs L crl crh cil cih).d2hi kinds widths modes P g₀ g₁ tol).bound.toBits := by
  have hT := trigJets_spec xs L crl crh cil cih (by omega) hc1 hc2 hc3 hc4
  obtain ⟨-, hsz, -⟩ := hT.2.2.2 hq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsz
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsz
  exact certificate_of_specs hL h0 h1 ht hT hq (fnoPoissonCheck_spec xs L _ _ _ _ _ _ kinds widths
    modes P g₀ g₁ tol hx hk hw hm hP (by rw [s1]; omega) (by rw [s2]; omega) (by rw [s3]; omega)
    (by rw [s4]; omega) (by rw [s5]; omega) (by rw [s6]; omega)) hs

end Library.Numerics.Poisson.Fno
