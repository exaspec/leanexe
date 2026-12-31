module

public import Library.Numerics.Fourier.Fft.Unrotate
public import Library.Numerics.Fourier.Fft.Vector

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Packed

open Library.Numerics.Float64.Trig (invPi halfPi)

@[inline] def component (inv half : Array UInt64) (z : Array Float) (n k : UInt64) :
    Float × Float :=
  let l := n - k
  let ar := z[(2*k).toNat]!
  let ai := z[(2*k+1).toNat]!
  let br := z[(2*l).toNat]!
  let bi := z[(2*l+1).toNat]!
  let u := even ar ai br bi
  let v := odd ar ai br bi
  let t := twiddleWith inv half (2*n) k
  rotateAdd u v (t.1, -t.2) true

def rejoin (inv half : Array UInt64) (z : Array Float) (n : UInt64) : Array Float :=
  buildPairs n (fun k => component inv half z n k)

theorem repack_norm (m k : ℕ) (h : ℕ → ℂ) :
    ‖Exact.repack m h k‖ ≤ ‖h k‖ + ‖h (2^m-k)‖ := by
  have u : ‖Exact.itwiddle (m+1) k‖ = 1 := by
    rw [← Exact.conjugate_phase, Complex.norm_conj, norm_twiddle]
  unfold Exact.repack
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, u, one_mul]
  rw [norm_div, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I]
  linarith [norm_add_le (h k) (conj (h (2^m-k))), norm_sub_le (h k) (conj (h (2^m-k))),
    Complex.norm_conj (h (2^m-k))]

theorem rejoin_point {z : Array Float} {m k : ℕ} {h : ℕ → ℂ} {M E : ℝ}
    (hm : m < 28) (hk : k < 2^m) (a : ApproxAt z k (h k) E)
    (b : ApproxAt z (2^m-k) (h (2^m-k)) E)
    (ha : ‖h k‖ ≤ M) (hb : ‖h (2^m-k)‖ ≤ M) (limit : M ≤ 2^1000) (err : E ≤ 2^997)
    {n : UInt64} (hn : n.toNat = 2^m) :
    ApproxAt (rejoin invPi halfPi z n) k (Exact.repack m h k) (joinError M E) := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have small : n.toNat < 2^63 := by omega
  let u := UInt64.ofNat k
  let v := n - u
  have hu : u.toNat = k := toNat_ofNat_lt (by omega)
  have hv : v.toNat = 2^m-k := by
    rw [show v = n - u by rfl, UInt64.toNat_sub_of_le _ _
      (by rw [UInt64.le_iff_toNat_le]; omega), hn, hu]
  have ai := index u (by omega)
  have bi := index v (by omega)
  unfold rejoin
  apply pairs_approx small _ (by omega)
  dsimp only [component]
  rw [ai.1, ai.2, bi.1, bi.2, hu, hv, ← twiddle_get hm hn hu hk]
  exact unrotate a.pair b.pair ha hb limit err hm hk

#print axioms rejoin_point

end Packed

end Library.Numerics.Fourier.Fft
