module

public import Library.Numerics.Interval.Crown.ExactMain

@[expose] public section

/-!
The program's forward pass equals the specification's.  `weights` and `biases` are `mapW` and
`mapB`, slices of `W` and `b`; `actBox` and `preBox` are `fwdAct` and `fwdPre`; and where every
relaxation of a hidden map is accepted, the lines of `relaxAt` are `specLines`: `tanhRelax` on
`fwdPre`, or the proposals.  The exact substitution and the magnitude pass read the lines only at
the neurons of hidden maps, so they agree for `progLines` and `specLines`, and the clause against
the exact substitution holds with the specification's lines (`crownBound_exact`).
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset

/-! ### The slices -/

theorem extract_get {xs : Array Float} {s t i : ℕ} (ht : t ≤ xs.size) (hi : i < t - s) :
    (xs.extract s t)[i]! = xs[s + i]! := by
  have hsz : (xs.extract s t).size = t - s := by simp [Array.size_extract]; omega
  rw [getElem!_pos (xs.extract s t) i (by omega), Array.getElem_extract,
    getElem!_pos xs (s + i) (by omega)]

theorem weights_eq {W : Array Float} {ns : Array UInt64} (hD : Dims ns) {k : ℕ} (hk : k < 1024)
    (hW : wOff ns (k + 1) ≤ W.size) : weights W ns (UInt64.ofNat k) = mapW W ns k := by
  have e : wOff ns (k + 1) = wOff ns k + dim ns (k + 1) * dim ns k := rfl
  have hs : (mapW W ns k).size = dim ns (k + 1) * dim ns k := by
    unfold mapW; simp [Array.size_extract]; omega
  apply Array.ext
  · rw [weights_size hD hk, hs]
  · intro i h1 h2
    have hi : i < dim ns (k + 1) * dim ns k := by rw [weights_size hD hk] at h1; exact h1
    have e1 := weights_get (W := W) hD hk hi
    have e2 : (mapW W ns k)[i]! = W[wOff ns k + i]! := extract_get hW (by omega)
    rw [getElem!_pos _ i h1] at e1
    rw [getElem!_pos _ i h2] at e2
    rw [e1, e2]

theorem biases_eq {b : Array Float} {ns : Array UInt64} (hD : Dims ns) {k : ℕ} (hk : k < 1024)
    (hb : bOff ns (k + 1) ≤ b.size) : biases b ns (UInt64.ofNat k) = mapB b ns k := by
  have e : bOff ns (k + 1) = bOff ns k + dim ns (k + 1) := rfl
  have hs : (mapB b ns k).size = dim ns (k + 1) := by
    unfold mapB; simp [Array.size_extract]; omega
  apply Array.ext
  · rw [biases_size hk, hs]
  · intro i h1 h2
    have hi : i < dim ns (k + 1) := by rw [biases_size hk] at h1; exact h1
    have e1 := biases_get (b := b) hD hk hi
    have e2 : (mapB b ns k)[i]! = b[bOff ns k + i]! := extract_get hb (by omega)
    rw [getElem!_pos _ i h1] at e1
    rw [getElem!_pos _ i h2] at e2
    rw [e1, e2]

/-! ### The boxes -/

/-- **The program's boxes of the layers are the specification's.** -/
theorem actBox_eq {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} (hD : Dims ns)
    (hW : W.size = wOff ns (depth ns)) (hb : b.size = bOff ns (depth ns)) {k : ℕ}
    (hk : k ≤ depth ns) : actBox W b ns lo hi (UInt64.ofNat k) = fwdAct W b ns lo hi k := by
  have hdep : depth ns < 1024 := by have := hD.1; unfold depth; omega
  have ek : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  unfold actBox
  have key := LeanExe.Dialect.loop_induction (n := UInt64.ofNat k)
    (init := (⟨0, lo, hi⟩ : IntervalVec))
    (f := fun j B => if B.status == 0 then
      tanhBox (intervalAffine (weights W ns j) (biases b ns j) B.lo B.hi ns[(j + 1).toNat]!
        ns[j.toNat]!) ns[(j + 1).toNat]!
    else B)
    (fun j B => B = fwdAct W b ns lo hi j) rfl
    (fun j B hj ih => by
      rw [ek] at hj
      have hj1 : j < 1024 := by omega
      subst ih
      show (if (fwdAct W b ns lo hi j).status == 0 then
        tanhBox (intervalAffine (weights W ns (UInt64.ofNat j)) (biases b ns (UInt64.ofNat j))
          (fwdAct W b ns lo hi j).lo (fwdAct W b ns lo hi j).hi
          ns[(UInt64.ofNat j + 1).toNat]! ns[(UInt64.ofNat j).toNat]!)
          ns[(UInt64.ofNat j + 1).toNat]! else fwdAct W b ns lo hi j) = _
      rw [weights_eq hD hj1 (by rw [hW]; exact wOff_mono ns (by omega)),
        biases_eq hD hj1 (by rw [hb]; exact bOff_mono ns (by omega)), ek1_toNat hj1,
        ek_toNat hj1]
      rfl)
  rw [ek] at key
  exact key

/-- **The program's boxes of the preactivations are the specification's.** -/
theorem preBox_eq {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} (hD : Dims ns)
    (hW : W.size = wOff ns (depth ns)) (hb : b.size = bOff ns (depth ns)) {k : ℕ}
    (hk : k < depth ns) : preBox W b ns lo hi (UInt64.ofNat k) = fwdPre W b ns lo hi k := by
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  unfold preBox
  rw [actBox_eq hD hW hb hk.le, weights_eq hD hk1 (by rw [hW]; exact wOff_mono ns (by omega)),
    biases_eq hD hk1 (by rw [hb]; exact bOff_mono ns (by omega)), ek1_toNat hk1, ek_toNat hk1]
  rfl

/-! ### The lines -/

/-- Two sets of lines agree at every neuron of a hidden map. -/
def LinesAgree (ns : Array UInt64) (Ln Ln' : Lines) : Prop :=
  ∀ k, k + 1 < depth ns → ∀ i < dim ns (k + 1), Ln.aL k i = Ln'.aL k i ∧ Ln.bL k i = Ln'.bL k i ∧
    Ln.aU k i = Ln'.aU k i ∧ Ln.bU k i = Ln'.bU k i ∧ Ln.M k i = Ln'.M k i

/-- **The program's lines are the specification's** where every relaxation of a hidden map is
accepted. -/
theorem progLines_agree {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float}
    {K : UInt64} (hD : Dims ns) (hW : W.size = wOff ns (depth ns)) (hb : b.size = bOff ns (depth ns))
    (hPs : P.size < 2 ^ 64)
    (hrel : ∀ k, k + 1 < depth ns → relaxStatus (relaxAt W b ns lo hi P K (UInt64.ofNat k))
      ns[(UInt64.ofNat k + 1).toNat]! = 0) :
    LinesAgree ns (progLines W b ns lo hi P K) (specLines W b ns lo hi P) := by
  intro k hk i hik
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  have hm : (ns[(UInt64.ofNat k + 1).toNat]!).toNat = dim ns (k + 1) := by
    rw [ek1_toNat hk1]; rfl
  have ei : (UInt64.ofNat i).toNat = i := ofNat_toNat (by have := hD.lt (k + 1); omega)
  have hY := preBox_eq (lo := lo) (hi := hi) hD hW hb (k := k) (by omega)
  obtain ⟨sY, -⟩ := relaxAt_facts (W := W) (b := b) (lo := lo) (hi := hi) (K := K) hD hk1 hPs
    (hrel k hk)
  have sY' := sY (by omega)
  have hall := (relaxStatus_spec _ _).1 (hrel k hk)
  rw [hm] at hall
  have hst := hall i hik
  set Y := preBox W b ns lo hi (UInt64.ofNat k) with hYd
  have hM : (progLines W b ns lo hi P K).M k i = (specLines W b ns lo hi P).M k i := by
    show max |val Y.lo i| |val Y.hi i| = max |val (fwdPre W b ns lo hi k).lo i|
      |val (fwdPre W b ns lo hi k).hi i|
    rw [hY]
  have eR : (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]! =
      if P.size.toUInt64 == 0 then tanhRelax Y.lo[i]! Y.hi[i]!
      else propose P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i)).toNat]!
        P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 1).toNat]!
        P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 2).toNat]!
        P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 3).toNat]! Y.lo[i]! Y.hi[i]! K := by
    unfold relaxAt
    rw [← hYd, ite_eq_left (by simpa using sY')]
    split
    · rw [LeanExe.Dialect.build_get (by rw [hm]; exact hik), ei]
    · rw [LeanExe.Dialect.build_get (by rw [hm]; exact hik), ei]
  by_cases hp0 : P.size = 0
  · have hp0' : (P.size.toUInt64 == 0) = true := by simp [hp0]
    rw [ite_eq_left hp0'] at eR
    refine ⟨?_, ?_, ?_, ?_, hM⟩ <;>
      simp only [progLines, specLines, hp0, ite_true] <;> rw [eR, hY]
  · have hp0' : ¬(P.size.toUInt64 == 0) = true := by
      simp only [beq_iff_eq]; intro h
      exact hp0 (by
        have := congrArg UInt64.toNat h
        rwa [toNat_toUInt64 hPs] at this)
    rw [ite_eq_right hp0'] at eR
    rw [eR] at hst
    obtain ⟨he, -⟩ := propose_facts hst
    rw [he] at eR
    have bo := bOff_le hD k
    have d1 := hD.lt (k + 1)
    have hsmall : bOff ns k + i < 2 ^ 32 := by nlinarith
    have a1 : (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i).toNat = bOff ns k + i := by
      rw [UInt64.toNat_add, bOffAt_toNat hD (by omega), ei]
      exact Nat.mod_eq_of_lt (by omega)
    have eo : (4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i)).toNat = 4 * (bOff ns k + i) := by
      rw [UInt64.toNat_mul, a1, show (4 : UInt64).toNat = 4 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have eo' : ∀ c : ℕ, c < 4 → (4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) +
        UInt64.ofNat c).toNat = 4 * (bOff ns k + i) + c := fun c hc => by
      rw [UInt64.toNat_add, eo, ofNat_toNat (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have e1 := eo' 1 (by norm_num)
    have e2 := eo' 2 (by norm_num)
    have e3 := eo' 3 (by norm_num)
    rw [show (UInt64.ofNat 1 : UInt64) = 1 from rfl] at e1
    rw [show (UInt64.ofNat 2 : UInt64) = 2 from rfl] at e2
    rw [show (UInt64.ofNat 3 : UInt64) = 3 from rfl] at e3
    refine ⟨?_, ?_, ?_, ?_, hM⟩ <;> simp only [progLines, specLines, hp0, ite_false] <;> rw [eR]
    · show value P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i)).toNat]!.toBits = _
      rw [eo]; rfl
    · show value P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 1).toNat]!.toBits = _
      rw [e1]; rfl
    · show value P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 2).toNat]!.toBits = _
      rw [e2]; rfl
    · show value P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 3).toNat]!.toBits = _
      rw [e3]; rfl

/-! ### The passes with agreeing lines -/

/-- The exact substitution reads the lines only at the neurons of hidden maps. -/
theorem exactState_agree {W b : Array Float} {ns : Array UInt64} {Ln Ln' : Lines}
    (hA : LinesAgree ns Ln Ln') (d : ℝ) (p : ℕ → ℝ) :
    ∀ r, r ≤ depth ns → (exactState W b ns Ln d p r).1 = (exactState W b ns Ln' d p r).1 ∧
      ∀ i < dim ns (depth ns - r),
        (exactState W b ns Ln d p r).2 i = (exactState W b ns Ln' d p r).2 i
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | r + 1, hr => by
    obtain ⟨h1, h2⟩ := exactState_agree hA d p r (by omega)
    have ek : depth ns - r = depth ns - 1 - r + 1 := by omega
    have ek' : depth ns - (r + 1) = depth ns - 1 - r := by omega
    rw [ek] at h2
    rw [ek']
    have e : exactState W b ns Ln d p (r + 1) = exactAffine W b ns (depth ns - 1 - r)
        (if r = 0 then exactState W b ns Ln d p r
          else exactTanh ns Ln (depth ns - 1 - r) (exactState W b ns Ln d p r)) := rfl
    have e' : exactState W b ns Ln' d p (r + 1) = exactAffine W b ns (depth ns - 1 - r)
        (if r = 0 then exactState W b ns Ln' d p r
          else exactTanh ns Ln' (depth ns - 1 - r) (exactState W b ns Ln' d p r)) := rfl
    rw [e, e']
    by_cases r0 : r = 0
    · rw [ite_eq_left r0, ite_eq_left r0, exactAffine_congr h1 h2]
      exact ⟨rfl, fun _ _ => rfl⟩
    · rw [ite_eq_right r0, ite_eq_right r0]
      have hk : depth ns - 1 - r + 1 < depth ns := by omega
      have t2 : ∀ i < dim ns (depth ns - 1 - r + 1),
          (exactTanh ns Ln (depth ns - 1 - r) (exactState W b ns Ln d p r)).2 i =
            (exactTanh ns Ln' (depth ns - 1 - r) (exactState W b ns Ln' d p r)).2 i :=
        fun i hi => by
          obtain ⟨a1, -, a3, -, -⟩ := hA _ hk i hi
          simp only [exactTanh]
          rw [h2 i hi, a1, a3]
      have t1 : (exactTanh ns Ln (depth ns - 1 - r) (exactState W b ns Ln d p r)).1 =
          (exactTanh ns Ln' (depth ns - 1 - r) (exactState W b ns Ln' d p r)).1 := by
        simp only [exactTanh]
        rw [h1]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨-, a2, -, a4, -⟩ := hA _ hk i (mem_range.mp hi)
        rw [h2 i (mem_range.mp hi), a2, a4]
      rw [exactAffine_congr t1 t2]
      exact ⟨rfl, fun _ _ => rfl⟩

/-- The magnitude pass reads the lines only at the neurons of hidden maps. -/
theorem absState_agree {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {Ln Ln' : Lines} (hA : LinesAgree ns Ln Ln') (d : ℝ) (p : ℕ → ℝ) :
    ∀ r, r ≤ depth ns → (absState W b ns lo hi Ln d p r).1 = (absState W b ns lo hi Ln' d p r).1 ∧
      ∀ i < dim ns (depth ns - r),
        (absState W b ns lo hi Ln d p r).2 i = (absState W b ns lo hi Ln' d p r).2 i
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | r + 1, hr => by
    obtain ⟨h1, h2⟩ := absState_agree hA d p r (by omega)
    have ek : depth ns - r = depth ns - 1 - r + 1 := by omega
    have ek' : depth ns - (r + 1) = depth ns - 1 - r := by omega
    rw [ek] at h2
    rw [ek']
    have e : absState W b ns lo hi Ln d p (r + 1) = absAffine W b ns lo hi (depth ns - 1 - r)
        (if r = 0 then absState W b ns lo hi Ln d p r
          else absTanh ns Ln (depth ns - 1 - r) (absState W b ns lo hi Ln d p r)) := rfl
    have e' : absState W b ns lo hi Ln' d p (r + 1) = absAffine W b ns lo hi (depth ns - 1 - r)
        (if r = 0 then absState W b ns lo hi Ln' d p r
          else absTanh ns Ln' (depth ns - 1 - r) (absState W b ns lo hi Ln' d p r)) := rfl
    rw [e, e']
    by_cases r0 : r = 0
    · rw [ite_eq_left r0, ite_eq_left r0, absAffine_congr h1 h2]
      exact ⟨rfl, fun _ _ => rfl⟩
    · rw [ite_eq_right r0, ite_eq_right r0]
      have hk : depth ns - 1 - r + 1 < depth ns := by omega
      have t2 : ∀ i < dim ns (depth ns - 1 - r + 1),
          (absTanh ns Ln (depth ns - 1 - r) (absState W b ns lo hi Ln d p r)).2 i =
            (absTanh ns Ln' (depth ns - 1 - r) (absState W b ns lo hi Ln' d p r)).2 i :=
        fun i hi => by
          obtain ⟨a1, -, a3, -, -⟩ := hA _ hk i hi
          simp only [absTanh]
          rw [h2 i hi, a1, a3]
      have t1 : (absTanh ns Ln (depth ns - 1 - r) (absState W b ns lo hi Ln d p r)).1 =
          (absTanh ns Ln' (depth ns - 1 - r) (absState W b ns lo hi Ln' d p r)).1 := by
        simp only [absTanh]
        rw [h1]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨a1, a2, a3, a4, a5⟩ := hA _ hk i (mem_range.mp hi)
        rw [h2 i (mem_range.mp hi), a1, a2, a3, a4, a5]
      rw [absAffine_congr t1 t2]
      exact ⟨rfl, fun _ _ => rfl⟩

theorem exactUpper_agree {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {Ln Ln' : Lines} (hA : LinesAgree ns Ln Ln') (d : ℝ) (p : ℕ → ℝ) :
    exactUpper W b ns lo hi Ln d p = exactUpper W b ns lo hi Ln' d p := by
  obtain ⟨h1, h2⟩ := exactState_agree (W := W) (b := b) hA d p (depth ns) le_rfl
  rw [Nat.sub_self] at h2
  unfold exactUpper
  rw [h1, sum_congr rfl fun j hj => by rw [h2 j (mem_range.mp hj)]]

theorem crownErr_agree {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {Ln Ln' : Lines} (hA : LinesAgree ns Ln Ln') (d : ℝ) (p : ℕ → ℝ) :
    crownErr W b ns lo hi Ln d p = crownErr W b ns lo hi Ln' d p := by
  obtain ⟨h1, h2⟩ := absState_agree (W := W) (b := b) (lo := lo) (hi := hi) hA d p (depth ns) le_rfl
  rw [Nat.sub_self] at h2
  unfold crownErr absTotal
  rw [h1, sum_congr rfl fun j hj => by rw [h2 j (mem_range.mp hj)]]

/-! ### The clause with the specification's lines -/

/-- **The precision of `crownBound` against the exact backward substitution.**  On valid moderate
input with proposals of magnitude at most 16, an accepted result has each end within `crownErr` of
the same backward substitution and concretization in exact arithmetic, with the lines `specLines`
of the specification's forward pass. -/
theorem crownBound_exact {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {d0 : Float} {p0 P : Array Float} {K : UInt64} (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (hn : ns.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hp : p0.size < 2 ^ 64) (hPs : P.size < 2 ^ 64) (hV : ValidCrown W b ns lo hi d0 p0 P K)
    (hM : Moderate W b ns lo hi d0 p0) (hPb : ∀ i < P.size, |val P i| ≤ 16)
    (h0 : (crownBound W b ns lo hi d0 p0 P K).status = 0) :
    |value (crownBound W b ns lo hi d0 p0 P K).hi.toBits -
        exactUpper W b ns lo hi (specLines W b ns lo hi P) (value d0.toBits) (val p0)| ≤
      crownErr W b ns lo hi (specLines W b ns lo hi P) (value d0.toBits) (val p0) ∧
    |value (crownBound W b ns lo hi d0 p0 P K).lo.toBits -
        exactLower W b ns lo hi (specLines W b ns lo hi P) (value d0.toBits) (val p0)| ≤
      crownErr W b ns lo hi (specLines W b ns lo hi P) (value d0.toBits) (val p0) := by
  obtain ⟨e1, e2⟩ := crownBound_exact_prog hW hb hn hl hh hp hPs hV hM hPb h0
  have hv := (validCrown_iff hW hb hn hl hh hp hPs).mpr hV
  obtain ⟨c1, c2, c3, hWs, hbs, hps, hls, hhs, -, -, hpf, fd, hbx, -⟩ := hV
  have hD : Dims ns := ⟨c2, c3⟩
  have hU0 : (upper W b ns lo hi P K d0 p0).status = 0 := by
    unfold crownBound at h0
    rw [ite_eq_left hv] at h0
    dsimp only at h0
    by_contra hne
    have h00 : ¬((upper W b ns lo hi P K d0 p0).status == 0 &&
        (upper W b ns lo hi P K (-d0) (negs p0)).status == 0) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]; exact fun h => absurd h hne
    rw [ite_eq_right h00] at h0
    split_ifs at h0 <;> simp at h0
  obtain ⟨-, -, u0⟩ := upper_sound (W := W) (b := b) (P := P) (K := K) (d := d0) (p := p0) hD c1
    hls hhs hbx hPs hps (fun i hi => hpf i (by omega)) fd
  have hA := progLines_agree (lo := lo) (hi := hi) (K := K) hD hWs hbs hPs (u0 hU0).2.1
  unfold exactLower at e2 ⊢
  rw [exactUpper_agree hA, crownErr_agree hA] at e1
  rw [exactUpper_agree hA, crownErr_agree hA] at e2
  exact ⟨e1, e2⟩

end Library.Numerics.Interval.Crown
