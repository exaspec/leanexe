module

public import Library.Numerics.Fourier.Fno.CellProof

@[expose] public section

/-!
One layer preserves the representation invariant.  `layerJets_sound` states that an accepted
layer gives `cout n` jets, valid when the input field is valid, and that whenever the input jets
enclose a family `z` on every cell (`FieldJets`), the output jets enclose the exact layer
`layerMap … z` on every cell.  A family that meets the invariant on the cells of a mesh of
`[0, L]` is integrable there (`field_integrable`) and lies in each channel's value intervals
(`field_cellBounds`), which are the premises of the Fourier coefficients.
-/

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64 ofNat_toNat)
open Library.Numerics.Integration (node CellBounds ValidNodes)
open Library.Numerics.Integration.Fourier (coeff)
open Library.Numerics.Fourier.Layer (cellAt jetTanh_valid cellAt_of_accepted cells_cover)
open MeasureTheory

/-! ### A family on the cells -/

theorem nodes_mono {xs : Array Float} {L : Float} (hV : ValidNodes xs 0.0 L) {n : ℕ}
    (hsz : xs.size = n + 1) : ∀ i < n, node xs i ≤ node xs (i + 1) :=
  fun i hi => hV.2.2.2.2.2.2 i (by omega)

theorem node_zero {xs : Array Float} {L : Float} (hV : ValidNodes xs 0.0 L) : node xs 0 = 0 := by
  rw [hV.2.2.2.2.1, zero_lit_value.2]

theorem node_last {xs : Array Float} {L : Float} (hV : ValidNodes xs 0.0 L) {n : ℕ}
    (hsz : xs.size = n + 1) : node xs n = value L.toBits := by
  have := hV.2.2.2.2.2.1
  rwa [hsz, Nat.add_sub_cancel] at this

theorem node_le {xs : Array Float} {L : Float} (hV : ValidNodes xs 0.0 L) {n : ℕ}
    (hsz : xs.size = n + 1) : ∀ i ≤ n, node xs 0 ≤ node xs i := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega)).trans (nodes_mono hV hsz k (by omega))

/-- A function enclosed with its derivatives on every cell of a mesh of `[0, L]` is integrable on
`[0, L]`. -/
theorem field_integrable {xs : Array Float} {L : Float} {n : ℕ} (hn : 0 < n)
    (hsz : xs.size = n + 1) (hV : ValidNodes xs 0.0 L) {J : ℕ → Jet2} {f : ℝ → ℝ}
    (hf : ∀ i < n, JetOn (J i) (node xs i) (node xs (i + 1)) f) :
    IntervalIntegrable f volume 0 (value L.toBits) := by
  have h0 := node_zero hV
  have hN := node_last hV hsz
  have hL : 0 ≤ value L.toBits := by rw [← h0, ← hN]; exact node_le hV hsz n le_rfl
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hL]
  intro x hx
  rw [← h0, ← hN] at hx
  obtain ⟨i, hi, hxi⟩ := cells_cover xs n hn (nodes_mono hV hsz) x hx
  obtain ⟨f₁, f₂, hf'⟩ := hf i hi
  exact (hf' x hxi).1.self_of_nhds.continuousAt.continuousWithinAt

/-- The value intervals of channel `j` of a field bound a function that its jets enclose. -/
theorem field_cellBounds {xs vlo vhi d1lo d1hi d2lo d2hi : Array Float} {n : UInt64} {j : ℕ}
    (hn : n.toNat ≤ 2 ^ 20) (hj : j ≤ 256) {f : ℝ → ℝ}
    (hf : ∀ i < n.toNat, JetOn (cellAt vlo vhi d1lo d1hi d2lo d2hi (j * n.toNat + i)) (node xs i)
      (node xs (i + 1)) f) :
    CellBounds f xs (LeanExe.build n fun i => vlo[(UInt64.ofNat j * n + i).toNat]!)
      (LeanExe.build n fun i => vhi[(UInt64.ofNat j * n + i).toNat]!) := by
  intro i hi _ x hx
  rw [LeanExe.Dialect.build_size] at hi
  have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
  have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
  have m1 : j * n.toNat ≤ 256 * 2 ^ 20 := Nat.mul_le_mul hj hn
  have e : (UInt64.ofNat j * n + UInt64.ofNat i).toNat = j * n.toNat + i := by
    rw [toNat_mul_add (by rw [hj', hi']; omega), hj', hi']
  rw [LeanExe.Dialect.build_get hi, LeanExe.Dialect.build_get hi, e]
  obtain ⟨f₁, f₂, hf'⟩ := hf i hi
  obtain ⟨-, -, c, -, -⟩ := hf' x hx
  exact ⟨c.2.2.2.1, c.2.2.2.2⟩

/-! ### Positions -/

theorem pos_div {k n : ℕ} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) :
    (UInt64.ofNat k / UInt64.ofNat n).toNat = k / n := by
  rw [UInt64.toNat_div, ofNat_toNat hk, ofNat_toNat hn]

theorem pos_mod {k n : ℕ} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) :
    (UInt64.ofNat k % UInt64.ofNat n).toNat = k % n := by
  rw [UInt64.toNat_mod, ofNat_toNat hk, ofNat_toNat hn]

/-- The position `c n + i` of channel `c` and cell `i`, read back as `(c, i)`. -/
theorem pos_split {c i n : ℕ} (hi : i < n) : (c * n + i) / n = c ∧ (c * n + i) % n = i := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem word_eq {a : UInt64} {k : ℕ} (h : a.toNat = k) (hk : k < 2 ^ 64) : a = UInt64.ofNat k := by
  apply UInt64.toNat_inj.mp
  rw [h, ofNat_toNat hk]

/-! ### One layer -/

theorem jetTanh_jetAt {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {k : ℕ} (hk : k < 2 ^ 64) :
    jetAt vlo vhi d1lo d1hi d2lo d2hi (UInt64.ofNat k) = cellAt vlo vhi d1lo d1hi d2lo d2hi k := by
  rw [jetAt_eq hk]; rfl

/-- **One layer.**  An accepted `layerJets` holds `cout n` jets, valid when the input field holds
`cin n` valid jets, and whenever the input jets enclose a family `z` on every cell of the mesh, the
output jets enclose the exact layer `layerMap … z` on every cell. -/
theorem layerJets_sound {xs P vlo vhi d1lo d1hi d2lo d2hi : Array Float} {L : Float}
    {kind cin cout K off n : UInt64} (hsz : xs.size = n.toNat + 1) (hn1 : 1 ≤ n.toNat)
    (hn : n.toNat ≤ 2 ^ 20) (hV : ValidNodes xs 0.0 L)
    (hk : kind.toNat = 0 ∨ kind.toNat = 1 ∨ kind.toNat = 2) (hcin : cin.toNat ≤ 256)
    (hcout : cout.toNat ≤ 256) (heq : kind.toNat = 1 → cin = cout) (hK : K.toNat ≤ 1024)
    (hoff : off.toNat ≤ 2 ^ 40)
    (hs : (layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L
      P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).status = 0) :
    let r := layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
      L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n
    (∀ a ∈ [r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi], a.size = cout.toNat * n.toNat) ∧
    (ValidJetVec vlo vhi d1lo d1hi d2lo d2hi (cin.toNat * n.toNat) →
      ValidJetVec r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi (cout.toNat * n.toNat)) ∧
    ∀ z, FieldJets xs n.toNat cin.toNat vlo vhi d1lo d1hi d2lo d2hi z →
      FieldJets xs n.toNat cout.toNat r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
        (layerMap P kind.toNat cin.toNat cout.toNat K.toNat off.toNat (value L.toBits) z) := by
  intro r
  have hcn : cout.toNat * n.toNat ≤ 256 * 2 ^ 20 := Nat.mul_le_mul hcout hn
  have hN : (cout * n).toNat = cout.toNat * n.toNat := w_mul (by omega)
  -- the jet of output position `p` in terms of its channel and cell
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
  -- the general shape of the three kinds: a vector of cell jets
  have collect : ∀ (cell : UInt64 → Jet2),
      r = collectJets (LeanExe.build (cout * n) cell) (cout * n) →
      (∀ c < cout.toNat, ∀ i < n.toNat, Accepted (cell (UInt64.ofNat (c * n.toNat + i))) →
        ∀ z, FieldJets xs n.toNat cin.toNat vlo vhi d1lo d1hi d2lo d2hi z →
          JetOn (cell (UInt64.ofNat (c * n.toNat + i))) (node xs i) (node xs (i + 1))
            (layerMap P kind.toNat cin.toNat cout.toNat K.toNat off.toNat (value L.toBits) z c)) →
      (ValidJetVec vlo vhi d1lo d1hi d2lo d2hi (cin.toNat * n.toNat) →
        ∀ p < cout.toNat * n.toNat, Accepted (cell (UInt64.ofNat p)) →
          JetValid (cell (UInt64.ofNat p))) →
      (∀ a ∈ [r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi], a.size = cout.toNat * n.toNat) ∧
      (ValidJetVec vlo vhi d1lo d1hi d2lo d2hi (cin.toNat * n.toNat) →
        ValidJetVec r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi (cout.toNat * n.toNat)) ∧
      ∀ z, FieldJets xs n.toNat cin.toNat vlo vhi d1lo d1hi d2lo d2hi z →
        FieldJets xs n.toNat cout.toNat r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
          (layerMap P kind.toNat cin.toNat cout.toNat K.toNat off.toNat (value L.toBits) z) := by
    intro cell hr hon hvalid
    obtain ⟨hacc, -, hdata⟩ := collectJets_spec (LeanExe.build (cout * n) cell) (cout * n)
    rw [← hr, hN] at hacc hdata
    have hs' : r.status = 0 := hs
    have hall := hacc.mp hs'
    obtain ⟨hsizes, hget⟩ := hdata hs'
    have hR : ∀ p < cout.toNat * n.toNat, (LeanExe.build (cout * n) cell)[p]! =
        cell (UInt64.ofNat p) := fun p hp => LeanExe.Dialect.build_get (by rw [hN]; exact hp)
    have hout : ∀ p < cout.toNat * n.toNat,
        cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi p = cell (UInt64.ofNat p) := fun p hp => by
      rw [← hR p hp]; exact cellAt_of_accepted (hall p hp) (hget p hp)
    refine ⟨hsizes, fun hvin => ?_, fun z hz c hc i hi => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsizes
      have hv : ∀ p < cout.toNat * n.toNat,
          JetValid (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi p) := fun p hp => by
        rw [hout p hp]
        exact hvalid hvin p hp (by rw [← hR p hp]; exact hall p hp)
      refine ⟨⟨hsizes.1, hsizes.2.1, fun p hp => ?_⟩, ⟨hsizes.2.2.1, hsizes.2.2.2.1, fun p hp => ?_⟩,
        ⟨hsizes.2.2.2.2.1, hsizes.2.2.2.2.2, fun p hp => ?_⟩⟩
      · obtain ⟨⟨-, f1, f2, o⟩, -, -⟩ := hv p hp; exact ⟨f1, f2, o⟩
      · obtain ⟨-, ⟨-, f1, f2, o⟩, -⟩ := hv p hp; exact ⟨f1, f2, o⟩
      · obtain ⟨-, -, ⟨-, f1, f2, o⟩⟩ := hv p hp; exact ⟨f1, f2, o⟩
    · have hp : c * n.toNat + i < cout.toNat * n.toNat := by
        have : c * n.toNat + n.toNat ≤ cout.toNat * n.toNat := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
        omega
      rw [hout _ hp]
      exact hon c hc i hi (by rw [← hR _ hp]; exact hall _ hp) z hz
  rcases hk with h0 | h1 | h2
  · -- the affine layer
    have hkw : kind = 0 := word_eq h0 (by norm_num)
    have hr : r = collectJets (LeanExe.build (cout * n) fun k =>
        affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n)) (cout * n) := by
      show layerJets _ _ xs L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n = _
      unfold layerJets; rw [hkw]; rfl
    refine collect _ hr (fun c hc i hi ha z hz => ?_) (fun _ p hp ha => ?_)
    · have hp : c * n.toNat + i < cout.toNat * n.toNat := by
        have : c * n.toNat + n.toNat ≤ cout.toNat * n.toNat := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
        omega
      obtain ⟨hd, hm⟩ := hsplit _ hp
      obtain ⟨sd, sm⟩ := pos_split (c := c) hi
      rw [hd, hm, sd, sm] at ha ⊢
      have e : layerMap P kind.toNat cin.toNat cout.toNat K.toNat off.toNat (value L.toBits) z c =
          affineMap P off.toNat cin.toNat cout.toNat z c := by
        unfold layerMap; rw [ite_eq_left h0]
      rw [e]
      have hc' : (UInt64.ofNat c).toNat = c := ofNat_toNat (by omega)
      have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
      have := affineCell_sound (P := P) (off := off) (cin := cin) (cout := cout) (n := n)
        (c := UInt64.ofNat c) (i := UInt64.ofNat i) hcin hcout hn (by rw [hc']; exact hc)
        (by rw [hi']; exact hi) hoff ha (z := z) (a := node xs i) (b := node xs (i + 1))
        (fun j hj => by rw [hi']; exact hz j hj i hi)
      rwa [hc'] at this
    · exact affineCell_valid hcin ha
  · -- the tanh layer
    have hkw : kind = 1 := word_eq h1 (by norm_num)
    have hce := heq h1
    have hr : r = collectJets (LeanExe.build (cout * n) fun k =>
        jetTanh (jetAt vlo vhi d1lo d1hi d2lo d2hi k)) (cout * n) := by
      show layerJets _ _ xs L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n = _
      unfold layerJets; rw [hkw]; rfl
    refine collect _ hr (fun c hc i hi ha z hz => ?_) (fun hvin p hp ha => ?_)
    · have : c * n.toNat ≤ 256 * 2 ^ 20 := Nat.mul_le_mul (by omega) hn
      rw [jetTanh_jetAt (by omega)] at ha ⊢
      have e : layerMap P kind.toNat cin.toNat cout.toNat K.toNat off.toNat (value L.toBits) z c =
          fun x => Real.tanh (z c x) := by
        unfold layerMap; rw [ite_eq_right (by omega), ite_eq_left h1]
      rw [e]
      obtain ⟨-, -, hT, -⟩ := jetTanh_sound (cellAt vlo vhi d1lo d1hi d2lo d2hi (c * n.toNat + i))
      exact (hT ha).2.1 _ _ _ (hz c (by rw [hce]; exact hc) i hi)
    · rw [jetTanh_jetAt (by omega)] at ha ⊢
      have hpc : p < cin.toNat * n.toNat := by rw [hce]; exact hp
      obtain ⟨⟨-, -, b1⟩, ⟨-, -, b2⟩, ⟨-, -, b3⟩⟩ := hvin
      obtain ⟨f1, f2, o1⟩ := b1 p hpc
      obtain ⟨g1, g2, o2⟩ := b2 p hpc
      obtain ⟨k1, k2, o3⟩ := b3 p hpc
      exact jetTanh_valid ⟨⟨rfl, f1, f2, o1⟩, ⟨rfl, g1, g2, o2⟩, ⟨rfl, k1, k2, o3⟩⟩ ha
  · -- the Fourier layer
    have hkw : kind = 2 := word_eq h2 (by norm_num)
    set cf := coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
      xs L vlo vhi n cin K with hcf
    have hr0 : r = if cf.status == 0 then
        collectJets (LeanExe.build (cout * n) fun k =>
          jetAdd (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n))
            (spectralCell Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
              xs L P (off + cout * cin + cout) cin cout K cf.relo cf.rehi cf.imlo cf.imhi (k / n)
              (k % n))) (cout * n)
        else ⟨1, #[], #[], #[], #[], #[], #[]⟩ := by
      show layerJets _ _ xs L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n = _
      unfold layerJets; rw [hkw]; rfl
    by_cases hcs : cf.status = 0
    swap
    · have hs' : r.status = 0 := hs
      rw [hr0, ite_eq_right (by simpa using hcs)] at hs'
      exact absurd hs' (by decide)
    have hr := hr0
    rw [ite_eq_left (by simpa using hcs)] at hr
    have hoffR : (off + cout * cin + cout).toNat =
        off.toNat + cout.toNat * cin.toNat + cout.toNat := by
      have : cout.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul hcout hcin
      rw [toNat_add_mul_add (by omega)]
    refine collect _ hr (fun c hc i hi ha z hz => ?_) (fun _ p hp ha => jetAdd_valid ha)
    have hp : c * n.toNat + i < cout.toNat * n.toNat := by
      have : c * n.toNat + n.toNat ≤ cout.toNat * n.toNat := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
      omega
    obtain ⟨hd, hm⟩ := hsplit _ hp
    obtain ⟨sd, sm⟩ := pos_split (c := c) hi
    rw [hd, hm, sd, sm] at ha ⊢
    have hc' : (UInt64.ofNat c).toNat = c := ofNat_toNat (by omega)
    have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
    obtain ⟨-, -, hT, -⟩ := jetAdd_sound
      (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (UInt64.ofNat c) (UInt64.ofNat i))
      (spectralCell Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P
        (off + cout * cin + cout) cin cout K cf.relo cf.rehi cf.imlo cf.imhi (UInt64.ofNat c)
        (UInt64.ofNat i))
    obtain ⟨hA, hB, hon, -⟩ := hT ha
    have hAff := affineCell_sound (P := P) (off := off) (cin := cin) (cout := cout) (n := n)
      (c := UInt64.ofNat c) (i := UInt64.ofNat i) hcin hcout hn (by rw [hc']; exact hc)
      (by rw [hi']; exact hi) hoff (accepted_of_valid hA) (z := z) (a := node xs i)
      (b := node xs (i + 1)) (fun j hj => by rw [hi']; exact hz j hj i hi)
    have hint : ∀ j < cin.toNat, IntervalIntegrable (z j) volume 0 (value L.toBits) :=
      fun j hj => field_integrable (by omega) hsz hV (fun i hi => hz j hj i hi)
    have hcb : ∀ j < cin.toNat, CellBounds (z j) xs
        (LeanExe.build n fun i => vlo[(UInt64.ofNat j * n + i).toNat]!)
        (LeanExe.build n fun i => vhi[(UInt64.ofNat j * n + i).toNat]!) :=
      fun j hj => field_cellBounds hn (by omega) (fun i hi => hz j hj i hi)
    have hoc : cout.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul hcout hcin
    have hSpec := spectralCell_sound (xs := xs) (P := P) (L := L) (offR := off + cout * cin + cout)
      (cin := cin) (cout := cout) (K := K) (c := UInt64.ofNat c) (i := UInt64.ofNat i)
      (relo := cf.relo) (rehi := cf.rehi) (imlo := cf.imlo) (imhi := cf.imhi) hcin hcout hK
      (by rw [hc']; exact hc) (by rw [hoffR]; omega) (accepted_of_valid hB)
      (ζ := fun j => coeff (z j) (value L.toBits))
      (fun j hj => coeffField_sound (by omega) hcin hK hn hcs j hj (z j) (hint j hj) (hcb j hj))
    have hcell : (UInt64.ofNat i + 1).toNat = i + 1 := by
      rw [w_add (by rw [hi']; show i + 1 < 2 ^ 64; omega), hi']; rfl
    rw [hi', hcell, hc', hoffR] at hSpec
    rw [hc'] at hAff
    have := hon _ _ _ _ hAff hSpec
    have e : layerMap P kind.toNat cin.toNat cout.toNat K.toNat off.toNat (value L.toBits) z c =
        affineMap P off.toNat cin.toNat cout.toNat z c +
          fun x => ∑ j ∈ Finset.range cin.toNat,
            (spectralSum (value L.toBits) K.toNat
              (multAt P ((off.toNat + cout.toNat * cin.toNat + cout.toNat) +
                (c * cin.toNat + j) * (2 * K.toNat + 1))
                ((off.toNat + cout.toNat * cin.toNat + cout.toNat) +
                  cout.toNat * cin.toNat * (2 * K.toNat + 1) +
                  (c * cin.toNat + j) * (2 * K.toNat + 1)) K.toNat)
              (coeff (z j) (value L.toBits)) 0 x).re := by
      unfold layerMap spectralMap
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    rw [e]
    exact this

end Library.Numerics.Fourier.Fno
