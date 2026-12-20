module

public import Library.Numerics.Fourier.Fno.AcceptCoeff
public import Library.Numerics.Fourier.Fno.Proof

@[expose] public section

/-!
Acceptance of the network for stated input limits.  `layerBound` is a bound of the output jets of a
layer from a bound `M` of its input jets and a bound `B` of its parameters: `2 (cin B M + B) + 1`
for an affine layer, `2^8 M^2` for tanh, and for a Fourier layer the affine bound plus the bound of
the spectral term, which `spectralCell_small` accumulates over the input channels from the spectral
sum's `spectralJet_small` with the Fourier coefficient bound `4M + 3`.  `budget` composes the bounds
over the layers from a bound `M₀` of the input field.  `layerJets_accepts` states that a layer whose
input jets are valid and at most `M ≤ 2^100` with parameters at most `B ≤ 2^100` is accepted with
output jets at most `layerBound`, and `fno_accepts` that a valid network whose budget stays within
`limitOf` before every layer is accepted.
-/

set_option exponentiation.threshold 4096

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Polynomial (Bounded Bounded.mono)
open Library.Numerics.LinearAlgebra.Interval (ofNat_toNat toNat_toUInt64)
open Library.Numerics.Integration (node ValidNodes)
open Library.Numerics.Fourier.Layer (cellAt cellAt_of_accepted)

theorem zeroJet_small : Small zeroJet 0 := by
  have z : Proper (⟨0, 0.0, 0.0⟩ : Interval) ∧ mag (⟨0, 0.0, 0.0⟩ : Interval) ≤ 0 := by
    refine ⟨⟨rfl, zero_lit_value.1, zero_lit_value.1, le_rfl⟩, ?_⟩
    show max |value (0.0 : Float).toBits| |value (0.0 : Float).toBits| ≤ 0
    rw [zero_lit_value.2, abs_zero, max_self]
  intro I hI
  simp only [zeroJet, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl <;> exact z

theorem chanBound_nonneg (K : ℕ) {L B M : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    0 ≤ chanBound K L B M := by
  unfold chanBound specT
  have := omegaB_nonneg K hL
  positivity

/-- The spectral term of one cell is accepted, with every channel's real jet at most `S` and the
sum over the `cin` channels at most `2 cin S + cin`. -/
theorem spectralCell_small {xs P relo rehi imlo imhi : Array Float} {L : Float}
    {offR cin cout K c i : UInt64} (hcin : cin.toNat ≤ 256) (hcout : cout.toNat ≤ 256)
    (hK : K.toNat ≤ 1024) (hc : c.toNat < cout.toNat) (hoff : offR.toNat ≤ 2 ^ 41)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 20 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 20)
    (fa : Finite xs[i.toNat]!.toBits) (fb : Finite xs[(i + 1).toNat]!.toBits)
    (ha : 0 ≤ value xs[i.toNat]!.toBits)
    (hab : value xs[i.toNat]!.toBits ≤ value xs[(i + 1).toNat]!.toBits)
    (hbL : value xs[(i + 1).toNat]!.toBits ≤ value L.toBits) {B Z : ℝ} (hB0 : 0 ≤ B) (hZ0 : 0 ≤ Z)
    (hR : ∀ j < cin.toNat, ∀ q < 2 * K.toNat + 1,
      Finite P[offR.toNat + (c.toNat * cin.toNat + j) * (2 * K.toNat + 1) + q]!.toBits ∧
      Finite P[offR.toNat + cout.toNat * cin.toNat * (2 * K.toNat + 1) +
        (c.toNat * cin.toNat + j) * (2 * K.toNat + 1) + q]!.toBits ∧
      |value P[offR.toNat + (c.toNat * cin.toNat + j) * (2 * K.toNat + 1) + q]!.toBits| ≤ B ∧
      |value P[offR.toNat + cout.toNat * cin.toNat * (2 * K.toNat + 1) +
        (c.toNat * cin.toNat + j) * (2 * K.toNat + 1) + q]!.toBits| ≤ B)
    (hz : ∀ t < cin.toNat * (2 * K.toNat + 1), Bounded ⟨0, relo[t]!, rehi[t]!⟩ Z ∧
      value relo[t]!.toBits ≤ value rehi[t]!.toBits ∧ Bounded ⟨0, imlo[t]!, imhi[t]!⟩ Z ∧
      value imlo[t]!.toBits ≤ value imhi[t]!.toBits)
    (hsmall : (omegaB K.toNat (value L.toBits) + 1) ^ 2 * (B * Z + 1) ≤ 2 ^ 700)
    (hS : 2 * cin.toNat * ((2 * K.toNat + 1) * (2 * specT (omegaB K.toNat (value L.toBits)) B Z + 1))
      + cin.toNat ≤ 2 ^ 879) :
    Small (spectralCell Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        xs L P offR cin cout K relo rehi imlo imhi c i)
      (2 * cin.toNat * ((2 * K.toNat + 1) * (2 * specT (omegaB K.toNat (value L.toBits)) B Z + 1))
        + cin.toNat) := by
  have hm : (2 * K + 1).toNat = 2 * K.toNat + 1 :=
    Library.Numerics.Integration.Fourier.count_toNat (by omega)
  have hb : ∀ f : UInt64 → Float, (LeanExe.build (2 * K + 1) f).size = 2 * K.toNat + 1 :=
    fun f => by rw [LeanExe.Dialect.build_size, hm]
  have hcc : c.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul (by omega) hcin
  have hoc : cout.toNat * cin.toNat * (2 * K.toNat + 1) ≤ 256 * 256 * 2049 :=
    Nat.mul_le_mul (Nat.mul_le_mul hcout hcin) (by omega)
  set S1 := (2 * K.toNat + 1) * (2 * specT (omegaB K.toNat (value L.toBits)) B Z + 1) with hS1
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by norm_num) hl
  have hS10 : 0 ≤ S1 := by
    rw [hS1]; unfold specT; have := omegaB_nonneg K.toNat hp; positivity
  have hcinr : (cin.toNat : ℝ) ≤ 256 := by exact_mod_cast hcin
  show Small (LeanExe.loop cin zeroJet fun j acc =>
      jetAdd acc (spectralJetWith Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi L xs[i.toNat]! xs[(i + 1).toNat]!
        (LeanExe.build (2 * K + 1) fun k => P[(offR + (c * cin + j) * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k =>
          P[(offR + cout * cin * (2 * K + 1) + (c * cin + j) * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => relo[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => rehi[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => imlo[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => imhi[(j * (2 * K + 1) + k).toNat]!)).re) _
  have key := LeanExe.Dialect.loop_induction (n := cin) (init := zeroJet)
    (f := fun j acc => jetAdd acc (spectralJetWith Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi L xs[i.toNat]! xs[(i + 1).toNat]!
        (LeanExe.build (2 * K + 1) fun k => P[(offR + (c * cin + j) * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k =>
          P[(offR + cout * cin * (2 * K + 1) + (c * cin + j) * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => relo[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => rehi[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => imlo[(j * (2 * K + 1) + k).toNat]!)
        (LeanExe.build (2 * K + 1) fun k => imhi[(j * (2 * K + 1) + k).toNat]!)).re)
    (fun k acc => Small acc (2 * (k : ℝ) * S1 + k))
    (by simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]; exact zeroJet_small)
    (fun k acc hk ih => by
      have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
      rw [Library.Numerics.Fourier.Fno.spectralJetWith_eq]
      set rre := LeanExe.build (2 * K + 1) fun q =>
        P[(offR + (c * cin + UInt64.ofNat k) * (2 * K + 1) + q).toNat]!
      set rim := LeanExe.build (2 * K + 1) fun q =>
        P[(offR + cout * cin * (2 * K + 1) + (c * cin + UInt64.ofNat k) * (2 * K + 1) + q).toNat]!
      set zrl := LeanExe.build (2 * K + 1) fun q => relo[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!
      set zrh := LeanExe.build (2 * K + 1) fun q => rehi[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!
      set zil := LeanExe.build (2 * K + 1) fun q => imlo[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!
      set zih := LeanExe.build (2 * K + 1) fun q => imhi[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!
      have kb : (c.toNat * cin.toNat + k) * (2 * K.toNat + 1) ≤ (256 * 256 + 256) * 2049 :=
        Nat.mul_le_mul (by omega) (by omega)
      have ep : ∀ q < 2 * K.toNat + 1, rre[q]! =
          P[offR.toNat + (c.toNat * cin.toNat + k) * (2 * K.toNat + 1) + q]! ∧
          rim[q]! = P[offR.toNat + cout.toNat * cin.toNat * (2 * K.toNat + 1) +
            (c.toNat * cin.toNat + k) * (2 * K.toNat + 1) + q]! := fun q hq => by
        have hq' : (UInt64.ofNat q).toNat = q := ofNat_toNat (by omega)
        have e1 : offR + (c * cin + UInt64.ofNat k) * (2 * K + 1) + UInt64.ofNat q =
            UInt64.ofNat (offR.toNat + (c.toNat * cin.toNat + k) * (2 * K.toNat + 1) + q) := by
          simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat]
          rfl
        have e2 : offR + cout * cin * (2 * K + 1) + (c * cin + UInt64.ofNat k) * (2 * K + 1) +
            UInt64.ofNat q = UInt64.ofNat (offR.toNat + cout.toNat * cin.toNat * (2 * K.toNat + 1) +
              (c.toNat * cin.toNat + k) * (2 * K.toNat + 1) + q) := by
          simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat]
          rfl
        have hq2 : q < (2 * K + 1).toNat := by rw [hm]; exact hq
        refine ⟨?_, ?_⟩
        · show (LeanExe.build (2 * K + 1) fun q =>
            P[(offR + (c * cin + UInt64.ofNat k) * (2 * K + 1) + q).toNat]!)[q]! = _
          rw [LeanExe.Dialect.build_get hq2, toNat_of_eq e1 (by omega)]
        · show (LeanExe.build (2 * K + 1) fun q => P[(offR + cout * cin * (2 * K + 1) +
            (c * cin + UInt64.ofNat k) * (2 * K + 1) + q).toNat]!)[q]! = _
          rw [LeanExe.Dialect.build_get hq2, toNat_of_eq e2 (by omega)]
      have ez : ∀ (A : Array Float), ∀ q < 2 * K.toNat + 1,
          (LeanExe.build (2 * K + 1) fun q => A[(UInt64.ofNat k * (2 * K + 1) + q).toNat]!)[q]! =
            A[k * (2 * K.toNat + 1) + q]! := fun A q hq => by
        have hq' : (UInt64.ofNat q).toNat = q := ofNat_toNat (by omega)
        have : k * (2 * K.toNat + 1) ≤ 256 * 2049 := Nat.mul_le_mul (by omega) (by omega)
        rw [LeanExe.Dialect.build_get (by rw [hm]; exact hq),
          toNat_mul_add (by rw [hk', hq', hm]; omega), hk', hq', hm]
      have ht : ∀ q < 2 * K.toNat + 1, k * (2 * K.toNat + 1) + q < cin.toNat * (2 * K.toNat + 1) :=
        fun q hq => by
          have : k * (2 * K.toNat + 1) + (2 * K.toNat + 1) ≤ cin.toNat * (2 * K.toNat + 1) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
          omega
      have hspec := spectralJet_small (rre := rre) (rim := rim) (zrl := zrl) (zrh := zrh)
        (zil := zil) (zih := zih) (L := L) (a := xs[i.toNat]!) (b := xs[(i + 1).toNat]!)
        (K := K.toNat) hK (hb _) (hb _) (hb _) (hb _) (hb _) (hb _) hL hl hh fa fb ha hab hbL hB0 hZ0
        (fun q hq => by
          rw [(ep q hq).1, (ep q hq).2]; exact hR k hk q hq)
        (fun q hq => by
          rw [ez relo q hq, ez rehi q hq, ez imlo q hq, ez imhi q hq]
          obtain ⟨⟨-, f1, f2, b1, b2⟩, -, ⟨-, g1, g2, c1, c2⟩, -⟩ := hz _ (ht q hq)
          exact ⟨f1, f2, b1, b2, g1, g2, c1, c2⟩)
        (fun q hq => by
          rw [ez relo q hq, ez rehi q hq, ez imlo q hq, ez imhi q hq]
          obtain ⟨-, o1, -, o2⟩ := hz _ (ht q hq)
          exact ⟨o1, o2⟩) hsmall
      have hkc : (k : ℝ) + 1 ≤ cin.toNat := by exact_mod_cast hk
      have hacc : 2 * (k : ℝ) * S1 + k ≤ 2 ^ 880 := by
        nlinarith [mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ cin.toNat by linarith) hS10]
      have hS1' : S1 ≤ 2 ^ 880 := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ cin.toNat by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith) hS10]
      have := jetAdd_small ih hspec hacc hS1'
      exact small_mono this (accum_le (acc := 2 * (k : ℝ) * S1 + k) (j := k) hS10 (by omega) le_rfl
        le_rfl))
  have hc' : ((cin.toNat : ℕ) : ℝ) = cin.toNat := rfl
  have := key
  rw [hS1] at this ⊢
  convert this using 2

theorem sum_slack {x : ℝ} (hx : 0 ≤ x) : x * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 1074 ≤ 2 * x + 1 := by
  have h1 : x * (1 / 2 ^ 50) ≤ x := by nlinarith
  have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by norm_num
  nlinarith

/-- A vector of jets that are all at most `G` is accepted, and its jets are the cells' jets. -/
theorem collect_small {cell : UInt64 → Jet2} {N : UInt64} {G : ℝ}
    (h : ∀ p < N.toNat, Small (cell (UInt64.ofNat p)) G) :
    (collectJets (LeanExe.build N cell) N).status = 0 ∧
      ∀ p < N.toNat, Small (cellAt (collectJets (LeanExe.build N cell) N).vlo
        (collectJets (LeanExe.build N cell) N).vhi (collectJets (LeanExe.build N cell) N).d1lo
        (collectJets (LeanExe.build N cell) N).d1hi (collectJets (LeanExe.build N cell) N).d2lo
        (collectJets (LeanExe.build N cell) N).d2hi p) G := by
  obtain ⟨hacc, -, hdata⟩ := collectJets_spec (LeanExe.build N cell) N
  have hR : ∀ p < N.toNat, (LeanExe.build N cell)[p]! = cell (UInt64.ofNat p) := fun p hp =>
    LeanExe.Dialect.build_get hp
  have hs : (collectJets (LeanExe.build N cell) N).status = 0 := hacc.mpr fun p hp => by
    rw [hR p hp]; exact accepted_of_valid (Library.Numerics.Interval.Jets.Small.valid (h p hp))
  obtain ⟨-, hget⟩ := hdata hs
  refine ⟨hs, fun p hp => ?_⟩
  rw [cellAt_of_accepted (by rw [hR p hp]; exact accepted_of_valid (Library.Numerics.Interval.Jets.Small.valid (h p hp)))
    (hget p hp), hR p hp]
  exact h p hp

/-- **Acceptance of one layer.**  A layer whose input jets are valid and at most `M`, with
`1 ≤ M ≤ limitOf kind`, with finite parameters at most `B`, `1 ≤ B ≤ 2^100`, on a mesh of `[0, L]` with
`2^-20 ≤ L ≤ 2^20`, is accepted, and its output jets are at most `layerBound`. -/
theorem layerJets_accepts {xs P vlo vhi d1lo d1hi d2lo d2hi : Array Float} {L : Float}
    {kind cin cout K off n : UInt64} (hsz : xs.size = n.toNat + 1) (hn1 : 1 ≤ n.toNat)
    (hn : n.toNat ≤ 2 ^ 20) (hV : ValidNodes xs 0.0 L) (hl : 1 / 2 ^ 20 ≤ value L.toBits)
    (hh : value L.toBits ≤ 2 ^ 20) (hk : kind.toNat = 0 ∨ kind.toNat = 1 ∨ kind.toNat = 2)
    (hcin : cin.toNat ≤ 256) (hcout : cout.toNat ≤ 256) (heq : kind.toNat = 1 → cin = cout)
    (hK : K.toNat ≤ 1024) (hoff : off.toNat ≤ 2 ^ 40)
    (hPs : off.toNat + psize kind.toNat cin.toNat cout.toNat K.toNat ≤ P.size)
    (hfin : ∀ j < P.size, Finite P[j]!.toBits) {B M : ℝ} (hB1 : 1 ≤ B) (hB : B ≤ 2 ^ 100)
    (hP : ∀ j < P.size, |value P[j]!.toBits| ≤ B) (hM1 : 1 ≤ M) (hM : M ≤ limitOf kind.toNat)
    (hin : ∀ k < cin.toNat * n.toNat, Small (cellAt vlo vhi d1lo d1hi d2lo d2hi k) M) :
    (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P kind
      cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).status = 0 ∧
    ∀ k < cout.toNat * n.toNat,
      Small (cellAt (layerJets Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi xs L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi
          n).vlo
        (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
          kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).vhi
        (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
          kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).d1lo
        (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
          kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).d1hi
        (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
          kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).d2lo
        (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
          kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).d2hi k)
        (layerBound kind.toNat cin.toNat K.toNat (value L.toBits) B M) := by
  have hcn : cout.toNat * n.toNat ≤ 256 * 2 ^ 20 := Nat.mul_le_mul hcout hn
  have hN : (cout * n).toNat = cout.toNat * n.toNat := w_mul (by omega)
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hcinr : (cin.toNat : ℝ) ≤ 256 := by exact_mod_cast hcin
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by norm_num) hl
  have hsplit : ∀ p < cout.toNat * n.toNat,
      UInt64.ofNat p / n = UInt64.ofNat (p / n.toNat) ∧
        UInt64.ofNat p % n = UInt64.ofNat (p % n.toNat) := fun p hp => by
    constructor
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, ofNat_toNat (by omega), ofNat_toNat (by
        have := Nat.div_le_self p n.toNat; omega)]
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, ofNat_toNat (by omega), ofNat_toNat (by
        have := Nat.mod_le p n.toNat; omega)]
  have hci : ∀ p < cout.toNat * n.toNat, p / n.toNat < cout.toNat ∧ p % n.toNat < n.toNat :=
    fun p hp => ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp), Nat.mod_lt _ (by omega)⟩
  have hcell : ∀ c < cin.toNat, ∀ i < n.toNat, c * n.toNat + i < cin.toNat * n.toNat :=
    fun c hc i hi => by
      have : c * n.toNat + n.toNat ≤ cin.toNat * n.toNat := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
      omega
  have hM7 : M ≤ 2 ^ 700 := by
    unfold limitOf at hM; split_ifs at hM <;> linarith
  have hBM : cin.toNat * B * M + B ≤ 2 ^ 880 := by
    have : B * M ≤ 2 ^ 800 := by nlinarith
    nlinarith
  rcases hk with h0 | h1 | h2
  · have hkw : kind = 0 := word_eq h0 (by norm_num)
    have hr : layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
        L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n =
        collectJets (LeanExe.build (cout * n) fun k =>
          affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n)) (cout * n) := by
      unfold layerJets; rw [hkw]; rfl
    have hlb : layerBound kind.toNat cin.toNat K.toNat (value L.toBits) B M =
        2 * (cin.toNat * B * M + B) + 1 := by unfold layerBound; rw [ite_eq_left h0]
    rw [hr, hlb, ← hN]
    refine collect_small fun p hp => ?_
    rw [hN] at hp
    obtain ⟨hd, hm⟩ := hsplit p hp
    obtain ⟨hc, hi⟩ := hci p hp
    rw [hd, hm]
    have hPs' : off.toNat + cout.toNat * cin.toNat + cout.toNat ≤ P.size := by
      unfold psize at hPs; rw [ite_eq_left h0] at hPs; omega
    exact affineCell_small hcin hcout hn (by rw [ofNat_toNat (by omega)]; exact hc)
      (by rw [ofNat_toNat (by omega)]; exact hi) hoff hPs' hfin hB0 hM0 hP
      (fun j hj => by rw [ofNat_toNat (by omega)]; exact hin _ (hcell j hj _ hi)) hBM
  · have hkw : kind = 1 := word_eq h1 (by norm_num)
    have hce := heq h1
    have hr : layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
        L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n =
        collectJets (LeanExe.build (cout * n) fun k =>
          jetTanh (jetAt vlo vhi d1lo d1hi d2lo d2hi k)) (cout * n) := by
      unfold layerJets; rw [hkw]; rfl
    have hlb : layerBound kind.toNat cin.toNat K.toNat (value L.toBits) B M = 2 ^ 8 * M ^ 2 := by
      unfold layerBound; rw [ite_eq_right (by omega), ite_eq_left h1]
    rw [hr, hlb, ← hN]
    refine collect_small fun p hp => ?_
    rw [hN] at hp
    rw [jetTanh_jetAt (by omega)]
    have hM2 : M ≤ 2 ^ 200 := by
      unfold limitOf at hM
      rw [ite_eq_right (by omega), ite_eq_left h1] at hM
      exact hM
    exact jetTanh_small (hin p (by rw [hce]; exact hp)) hM1 hM2
  · have hkw : kind = 2 := word_eq h2 (by norm_num)
    have hPs' : off.toNat + cout.toNat * cin.toNat + cout.toNat +
        2 * (cout.toNat * cin.toNat * (2 * K.toNat + 1)) ≤ P.size := by
      unfold psize at hPs; rw [ite_eq_right (by omega), ite_eq_left h2] at hPs; omega
    have hM3 : M ≤ 2 ^ 390 := by
      unfold limitOf at hM
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hM
      exact hM
    -- the coefficients
    obtain ⟨hcs, hzb⟩ := coeffField_bounded (vlo := vlo) (vhi := vhi) (cin := cin) (K := K) hsz hn
      hcin hK hV hp hl hh hM0 hM3 fun j hj i hi => by
        obtain ⟨⟨-, f1, f2, o⟩, m⟩ := hin _ (hcell j hj i hi)
          (cellAt vlo vhi d1lo d1hi d2lo d2hi (j * n.toNat + i)).val (by simp)
        exact ⟨f1, f2, o, (le_max_left _ _).trans m, (le_max_right _ _).trans m⟩
    set cf := coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
      xs L vlo vhi n cin K with hcf
    have hr : layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
        L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n =
        collectJets (LeanExe.build (cout * n) fun k =>
          jetAdd (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n))
            (spectralCell Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
              xs L P (off + cout * cin + cout) cin cout K cf.relo cf.rehi cf.imlo cf.imhi (k / n)
              (k % n))) (cout * n) := by
      unfold layerJets; rw [hkw]
      show (if cf.status == 0 then _ else _) = _
      rw [ite_eq_left (by simpa using hcs)]
    set Z := 2 * (2 * (M * 1) + 1) + 1 with hZ
    have hZ0 : 0 ≤ Z := by positivity
    have hZb : Z ≤ 2 ^ 393 := by nlinarith
    have hΩ := omegaB_le K.toNat hK hl
    have hΩ0 := omegaB_nonneg K.toNat hp
    have a1 : (omegaB K.toNat (value L.toBits) + 1) ^ 2 ≤ 2 ^ 82 := by nlinarith
    have a2 : B * Z + 1 ≤ 2 ^ 494 := by nlinarith
    have hcore : (omegaB K.toNat (value L.toBits) + 1) ^ 2 * (B * Z + 1) ≤ 2 ^ 576 :=
      calc _ ≤ (2 : ℝ) ^ 82 * 2 ^ 494 := mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = 2 ^ 576 := by norm_num
    have hsmall : (omegaB K.toNat (value L.toBits) + 1) ^ 2 * (B * Z + 1) ≤ 2 ^ 700 :=
      hcore.trans (by norm_num)
    have hS1e : (2 * K.toNat + 1) * (2 * specT (omegaB K.toNat (value L.toBits)) B Z + 1) =
        chanBound K.toNat (value L.toBits) B M := rfl
    set S1 := chanBound K.toNat (value L.toBits) B M with hS1
    have hS1b : S1 ≤ 2 ^ 600 := by
      rw [← hS1e]; unfold specT
      have hKr : (K.toNat : ℝ) ≤ 1024 := by exact_mod_cast hK
      have e : 300 * (omegaB K.toNat (value L.toBits) + 1) ^ 2 * (B * Z + 1) =
          300 * ((omegaB K.toNat (value L.toBits) + 1) ^ 2 * (B * Z + 1)) := by ring
      rw [e]
      have hX0 : 0 ≤ (omegaB K.toNat (value L.toBits) + 1) ^ 2 * (B * Z + 1) := by positivity
      generalize (omegaB K.toNat (value L.toBits) + 1) ^ 2 * (B * Z + 1) = X at hcore hX0 ⊢
      have f1 : 2 * (K.toNat : ℝ) + 1 ≤ 2049 := by linarith
      have f2 : 2 * (300 * X) + 1 ≤ 2 ^ 586 := by
        have : (600 : ℝ) * 2 ^ 576 + 1 ≤ 2 ^ 586 := by norm_num
        linarith
      calc _ ≤ (2049 : ℝ) * 2 ^ 586 := mul_le_mul f1 f2 (by linarith) (by norm_num)
        _ ≤ 2 ^ 600 := by norm_num
    have hS10 : 0 ≤ S1 := chanBound_nonneg K.toNat hp hB0 hM0
    have hS : 2 * cin.toNat * S1 + cin.toNat ≤ 2 ^ 879 := by nlinarith
    have hlb : layerBound kind.toNat cin.toNat K.toNat (value L.toBits) B M =
        2 * ((2 * (cin.toNat * B * M + B) + 1) + (2 * cin.toNat * S1 + cin.toNat)) + 1 := by
      unfold layerBound; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hr, hlb, ← hN]
    refine collect_small fun p hp => ?_
    rw [hN] at hp
    obtain ⟨hd, hm⟩ := hsplit p hp
    obtain ⟨hc, hi⟩ := hci p hp
    rw [hd, hm]
    have hc' : (UInt64.ofNat (p / n.toNat)).toNat = p / n.toNat := ofNat_toNat (by omega)
    have hi' : (UInt64.ofNat (p % n.toNat)).toNat = p % n.toNat := ofNat_toNat (by omega)
    have hA := affineCell_small (P := P) (off := off) (cin := cin) (cout := cout) (n := n)
      (c := UInt64.ofNat (p / n.toNat)) (i := UInt64.ofNat (p % n.toNat)) hcin hcout hn
      (by rw [hc']; exact hc) (by rw [hi']; exact hi) hoff (by omega) hfin hB0 hM0 hP
      (fun j hj => by rw [hi']; exact hin _ (hcell j hj _ hi)) hBM
    have hoffR : (off + cout * cin + cout).toNat =
        off.toNat + cout.toNat * cin.toNat + cout.toNat := by
      have : cout.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul hcout hcin
      rw [toNat_add_mul_add (by omega)]
    have hi1 : (UInt64.ofNat (p % n.toNat) + 1).toNat = p % n.toNat + 1 := by
      rw [w_add (by rw [hi']; show p % n.toNat + 1 < 2 ^ 64; omega), hi']; rfl
    have hxs := hV.2.2.2.1
    have n0 := node_le hV hsz (p % n.toNat) (by omega)
    have n1 := nodes_mono hV hsz (p % n.toNat) hi
    have n2 := node_le hV hsz (p % n.toNat + 1) (by omega)
    have nL := node_last hV hsz
    have nz := node_zero hV
    have mono_to_last : node xs (p % n.toNat + 1) ≤ node xs n.toNat := by
      have key : ∀ d, p % n.toNat + 1 + d ≤ n.toNat →
          node xs (p % n.toNat + 1) ≤ node xs (p % n.toNat + 1 + d) := by
        intro d hd
        induction d with
        | zero => exact le_rfl
        | succ e ih => exact (ih (by omega)).trans (nodes_mono hV hsz _ (by omega))
      have := key (n.toNat - (p % n.toNat + 1)) (by omega)
      rwa [show p % n.toNat + 1 + (n.toNat - (p % n.toNat + 1)) = n.toNat by omega] at this
    have hS' := spectralCell_small (xs := xs) (P := P) (L := L) (offR := off + cout * cin + cout)
      (cin := cin) (cout := cout) (K := K) (c := UInt64.ofNat (p / n.toNat))
      (i := UInt64.ofNat (p % n.toNat)) (relo := cf.relo) (rehi := cf.rehi) (imlo := cf.imlo)
      (imhi := cf.imhi) hcin hcout hK (by rw [hc']; exact hc)
      (by rw [hoffR]; have : cout.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul hcout hcin; omega)
      hV.2.2.1 hl hh (by rw [hi']; exact hxs _ (by omega)) (by rw [hi1]; exact hxs _ (by omega))
      (by rw [hi']; rw [nz] at n0; exact n0) (by rw [hi', hi1]; exact n1)
      (by rw [hi1]; rw [← nL]; exact mono_to_last) hB0 hZ0
      (fun j hj q hq => by
        have hjq : (p / n.toNat * cin.toNat + j) * (2 * K.toNat + 1) + q <
            cout.toNat * cin.toNat * (2 * K.toNat + 1) := by
          have e1 : (p / n.toNat * cin.toNat + j) * (2 * K.toNat + 1) + (2 * K.toNat + 1) ≤
              cout.toNat * cin.toNat * (2 * K.toNat + 1) := by
            rw [← Nat.succ_mul]
            refine Nat.mul_le_mul_right _ ?_
            have : p / n.toNat * cin.toNat + cin.toNat ≤ cout.toNat * cin.toNat := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
            omega
          omega
        rw [hoffR, hc']
        refine ⟨hfin _ (by omega), hfin _ (by omega), hP _ (by omega), hP _ (by omega)⟩)
      (fun t ht => hzb t ht) hsmall (by rw [hS1e]; exact hS)
    rw [hS1e] at hS'
    have hsum := jetAdd_small hA hS' (by nlinarith) (by nlinarith)
    refine small_mono hsum ?_
    have : (0 : ℝ) ≤ 2 * (cin.toNat * B * M + B) + 1 + (2 * cin.toNat * S1 + cin.toNat) := by
      positivity
    exact sum_slack this

theorem layerBound_ge_one {kind cin K : ℕ} {L B M : ℝ} (hL : 0 < L) (hB : 1 ≤ B) (hM : 1 ≤ M) :
    1 ≤ layerBound kind cin K L B M := by
  have hc := chanBound_nonneg K hL (show 0 ≤ B by linarith) (show 0 ≤ M by linarith)
  unfold layerBound
  split_ifs
  · have : (0 : ℝ) ≤ cin * B * M := by positivity
    linarith
  · nlinarith
  · have : (0 : ℝ) ≤ cin * B * M := by positivity
    have : (0 : ℝ) ≤ 2 * cin * chanBound K L B M + cin := by positivity
    linarith

theorem budget_ge_one {kinds widths modes : Array UInt64} {L B M₀ : ℝ} (hL : 0 < L) (hB : 1 ≤ B)
    (hM : 1 ≤ M₀) (l : ℕ) : 1 ≤ budget kinds widths modes L B M₀ l := by
  induction l with
  | zero => exact hM
  | succ k ih => exact layerBound_ge_one hL hB ih

theorem offset_mono {kinds widths modes : Array UInt64} {a b : ℕ} (h : a ≤ b) :
    offset kinds widths modes a ≤ offset kinds widths modes b := by
  unfold offset
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

/-- **Acceptance.**  For arrays of fewer than `2^29` elements, valid input within the stated limits
is accepted, and the output jets are at most the budget after the last layer. -/
theorem fno_accepts (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (h0 : xs.size < 2 ^ 29)
    (hk : kinds.size < 2 ^ 29) (hw : widths.size < 2 ^ 29) (hm : modes.size < 2 ^ 29)
    (hP : P.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29) (h2 : vhi.size < 2 ^ 29)
    (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29) (h5 : d2lo.size < 2 ^ 29)
    (h6 : d2hi.size < 2 ^ 29) (hv : ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P)
    {B M₀ : ℝ} (hlim : FnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P B M₀) :
    let r := fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P
    r.status = 0 ∧ ∀ k < widths[kinds.size]!.toNat * (xs.size - 1),
      Small (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi k)
        (budget kinds widths modes (value L.toBits) B M₀ kinds.size) := by
  have hiff := validFno_iff (xs := xs) (L := L) (vlo := vlo) (vhi := vhi) (d1lo := d1lo)
    (d1hi := d1hi) (d2lo := d2lo) (d2hi := d2hi) (kinds := kinds) (widths := widths)
    (modes := modes) (P := P) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hl, hh, hB1, hB, hPb, hM1, hin, hbud⟩ := hlim
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by norm_num) hl
  unfold fno fnoWith
  rw [ite_eq_left (hiff.mpr hv), copyArr_eq (by omega), copyArr_eq (by omega),
    copyArr_eq (by omega), copyArr_eq (by omega), copyArr_eq (by omega), copyArr_eq (by omega)]
  obtain ⟨hs2, hs20, hL, hV, hN, hW, hM, w1, w2, hok, hT, hF, hJ⟩ := hv
  have hx : xs.size.toUInt64.toNat = xs.size := toNat_toUInt64 (by omega)
  have hkn : kinds.size.toUInt64.toNat = kinds.size := toNat_toUInt64 (by omega)
  have hn : (xs.size.toUInt64 - 1).toNat = xs.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hx]; show 1 ≤ xs.size; omega),
      hx]; rfl
  set n := xs.size.toUInt64 - 1 with hndef
  set step := fun (l : UInt64) (s : FnoState) =>
    if s.status == 0 then
      let r := layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        xs L P kinds[l.toNat]! widths[l.toNat]! widths[(l + 1).toNat]! modes[l.toNat]! s.off s.vlo
        s.vhi s.d1lo s.d1hi s.d2lo s.d2hi n
      (⟨r.status, s.off + paramSize kinds[l.toNat]! widths[l.toNat]! widths[(l + 1).toNat]!
        modes[l.toNat]!, r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi⟩ : FnoState)
    else s with hstep
  -- the input jets
  have hin0 : ∀ k < widths[0]!.toNat * (xs.size - 1),
      Small (cellAt vlo vhi d1lo d1hi d2lo d2hi k) M₀ := by
    intro k hk
    obtain ⟨⟨-, -, b1⟩, ⟨-, -, b2⟩, ⟨-, -, b3⟩⟩ := hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hin
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hin
    obtain ⟨f1, f2, o1⟩ := b1 k hk
    obtain ⟨g1, g2, o2⟩ := b2 k hk
    obtain ⟨k1, k2, o3⟩ := b3 k hk
    exact small_of ⟨⟨rfl, f1, f2, o1⟩, ⟨rfl, g1, g2, o2⟩, ⟨rfl, k1, k2, o3⟩⟩
      (max_le (m1 k hk) (m2 k hk)) (max_le (m3 k hk) (m4 k hk)) (max_le (m5 k hk) (m6 k hk))
  have hloop := LeanExe.Dialect.loop_induction (n := kinds.size.toUInt64)
    (init := (⟨0, 0, vlo, vhi, d1lo, d1hi, d2lo, d2hi⟩ : FnoState)) (f := step)
    (fun l s => s.status = 0 ∧ s.off.toNat = offset kinds widths modes l ∧
      ∀ k < widths[l]!.toNat * (xs.size - 1),
        Small (cellAt s.vlo s.vhi s.d1lo s.d1hi s.d2lo s.d2hi k)
          (budget kinds widths modes (value L.toBits) B M₀ l))
    ⟨rfl, by simp [offset], hin0⟩ (fun k s hk ih => by
      rw [hkn] at hk
      obtain ⟨hs, hoff, hcells⟩ := ih
      have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
      have hk1 : (UInt64.ofNat k + 1).toNat = k + 1 := by
        rw [w_add (by rw [hk']; show k + 1 < 2 ^ 64; omega), hk']; rfl
      obtain ⟨kk, a1, a2, a3, a4, a5, a6⟩ := hok k hk
      have hoffle := offset_le hok k hk.le
      have hk30 : k * 2 ^ 30 ≤ 256 * 2 ^ 30 := Nat.mul_le_mul_right _ (by omega)
      have e : step (UInt64.ofNat k) s = ⟨(layerJets Library.Numerics.Float64.Trig.invPi
          Library.Numerics.Float64.Trig.halfPi xs L P kinds[k]! widths[k]! widths[k + 1]! modes[k]!
          s.off s.vlo s.vhi s.d1lo s.d1hi s.d2lo s.d2hi n).status,
          s.off + paramSize kinds[k]! widths[k]! widths[k + 1]! modes[k]!,
          (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
            kinds[k]! widths[k]! widths[k + 1]! modes[k]! s.off s.vlo s.vhi s.d1lo s.d1hi s.d2lo
            s.d2hi n).vlo,
          (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
            kinds[k]! widths[k]! widths[k + 1]! modes[k]! s.off s.vlo s.vhi s.d1lo s.d1hi s.d2lo
            s.d2hi n).vhi,
          (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
            kinds[k]! widths[k]! widths[k + 1]! modes[k]! s.off s.vlo s.vhi s.d1lo s.d1hi s.d2lo
            s.d2hi n).d1lo,
          (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
            kinds[k]! widths[k]! widths[k + 1]! modes[k]! s.off s.vlo s.vhi s.d1lo s.d1hi s.d2lo
            s.d2hi n).d1hi,
          (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
            kinds[k]! widths[k]! widths[k + 1]! modes[k]! s.off s.vlo s.vhi s.d1lo s.d1hi s.d2lo
            s.d2hi n).d2lo,
          (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
            kinds[k]! widths[k]! widths[k + 1]! modes[k]! s.off s.vlo s.vhi s.d1lo s.d1hi s.d2lo
            s.d2hi n).d2hi⟩ := by
        simp only [hstep]
        rw [ite_eq_left (by simpa using hs), hk', hk1]
      rw [e]
      have hPs : s.off.toNat + psize kinds[k]!.toNat widths[k]!.toNat widths[k + 1]!.toNat
          modes[k]!.toNat ≤ P.size := by
        rw [hoff, hT]
        have : offset kinds widths modes (k + 1) = offset kinds widths modes k +
            psize kinds[k]!.toNat widths[k]!.toNat widths[k + 1]!.toNat modes[k]!.toNat := by
          unfold offset; rw [Finset.sum_range_succ]
        rw [← this]
        exact offset_mono (by omega)
      have hbk : budget kinds widths modes (value L.toBits) B M₀ k ≤ limitOf kinds[k]!.toNat :=
        hbud k hk
      have hb1 := budget_ge_one (kinds := kinds) (widths := widths) (modes := modes) hp hB1 hM1 k
      obtain ⟨hst, hsm⟩ := layerJets_accepts (xs := xs) (P := P) (L := L) (kind := kinds[k]!)
        (cin := widths[k]!) (cout := widths[k + 1]!) (K := modes[k]!) (off := s.off) (n := n)
        (vlo := s.vlo) (vhi := s.vhi) (d1lo := s.d1lo) (d1hi := s.d1hi) (d2lo := s.d2lo)
        (d2hi := s.d2hi) (by rw [hn]; omega) (by rw [hn]; omega) (by rw [hn]; omega) hV hl hh kk
        a2 a4 (fun h => UInt64.toNat_inj.mp (a5 h)) a6 (by rw [hoff]; omega) hPs hF hB1 hB hPb hb1
        hbk (by rw [hn]; exact hcells)
      have hps := paramSize_eq (kind := kinds[k]!) (cin := widths[k]!) (cout := widths[k + 1]!)
        (K := modes[k]!) a2 a4 a6
      have hpb := psize_le (kind := kinds[k]!.toNat) a2 a4 a6
      refine ⟨hst, ?_, ?_⟩
      · show (s.off + paramSize kinds[k]! widths[k]! widths[k + 1]! modes[k]!).toNat = _
        have : offset kinds widths modes (k + 1) = offset kinds widths modes k +
            psize kinds[k]!.toNat widths[k]!.toNat widths[k + 1]!.toNat modes[k]!.toNat := by
          unfold offset; rw [Finset.sum_range_succ]
        rw [w_add (by rw [hoff, hps]; omega), hoff, hps, this]
      · rw [hn] at hsm
        exact hsm)
  rw [hkn] at hloop
  have key : ∀ s : FnoState, (s.status = 0 ∧ s.off.toNat = offset kinds widths modes kinds.size ∧
      ∀ k < widths[kinds.size]!.toNat * (xs.size - 1),
        Small (cellAt s.vlo s.vhi s.d1lo s.d1hi s.d2lo s.d2hi k)
          (budget kinds widths modes (value L.toBits) B M₀ kinds.size)) →
      let r : JetVec := if s.status == 0 then ⟨0, s.vlo, s.vhi, s.d1lo, s.d1hi, s.d2lo, s.d2hi⟩
        else ⟨1, #[], #[], #[], #[], #[], #[]⟩
      r.status = 0 ∧ ∀ k < widths[kinds.size]!.toNat * (xs.size - 1),
        Small (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi k)
          (budget kinds widths modes (value L.toBits) B M₀ kinds.size) := by
    rintro s ⟨hs, -, hc⟩
    simp only
    rw [ite_eq_left (beq_iff_eq.mpr hs)]
    exact ⟨rfl, hc⟩
  exact key _ hloop

/-- **The relation of `fno`** for arrays of fewer than `2^29` elements: soundness by
`fno_sound_spec`, and acceptance and the output's budget within the stated limits by
`fno_accepts`. -/
theorem fno_spec (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (h0 : xs.size < 2 ^ 29)
    (hk : kinds.size < 2 ^ 29) (hw : widths.size < 2 ^ 29) (hm : modes.size < 2 ^ 29)
    (hP : P.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29) (h2 : vhi.size < 2 ^ 29)
    (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29) (h5 : d2lo.size < 2 ^ 29)
    (h6 : d2hi.size < 2 ^ 29) :
    FnoSpec xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P
      (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P) :=
  ⟨fno_sound_spec xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P h0 hk hw hm hP h1 h2 h3 h4
    h5 h6, fun hv _ _ hlim => (fno_accepts xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P h0
      hk hw hm hP h1 h2 h3 h4 h5 h6 hv hlim)⟩

end Library.Numerics.Fourier.Fno
