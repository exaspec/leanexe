module

public import Library.Numerics.Trajectory.Spec
public import Library.Numerics.Trajectory.Gronwall
public import Library.Numerics.Trajectory.PolyProof
public import Library.Numerics.Interval.Elementary.ExpLogProof
public import LeanExe.Dialect.ArrayLemmas

@[expose] public section

/-!
The soundness of the trajectory checker.  `segmentStep_sound` states what an accepted segment
gives: from the acceptance of the intervals that bound `F'` on the tube and the residual, and of
the interval `G` of the Grönwall bound, `segment_bound` applies with the values of their ends, so
every solution on the segment whose start the incoming interval encloses stays within the upper
end of `G` of the segment's polynomial, and the outgoing interval encloses the solution at the
segment's end.  `certify_certified` applies `segmentStep_sound` to every segment by induction over
the loop with `LeanExe.Dialect.loop_induction`, and `valid_iff` states the input test as `Valid`.
-/

namespace Library.Numerics.Trajectory

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial LeanExe.Dialect

set_option exponentiation.threshold 4096

/-! ### Floats and intervals -/

theorem kFloor_value : Finite kFloor.toBits ∧ value kFloor.toBits = 1 / 2 ^ 32 := by
  have hb : kFloor.toBits = 0x3DF0000000000000 :=
    Library.Numerics.Bounds.toBits_ofBits_of_finite (by decide)
  have hs : Wasm.IEEE64.scaledValue 0x3DF0000000000000 = 2 ^ 1042 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

theorem add_hi_finite {a b : Interval} (h : (add a b).status = 0) :
    Finite (add a b).hi.toBits := by
  unfold add at h ⊢
  obtain ⟨-, -, hh, he⟩ := join_accepted h
  rw [he]
  exact (upper (outAdd_accepted hh).2.2).1

theorem contains_between {i : Interval} {x y : ℝ} (hx : Contains i x)
    (h1 : value i.lo.toBits ≤ y) (h2 : y ≤ value i.hi.toBits) : Contains i y :=
  ⟨hx.1, hx.2.1, hx.2.2.1, h1, h2⟩

theorem poly_eval_zero (p : Array Float) (hp : 0 < p.size) :
    (poly p).eval 0 = value p[(0 : UInt64).toNat]!.toBits := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, poly_coeff, ite_eq_left hp]
  rfl

theorem pointsI_size (a : Array Float) (hs : a.size < 2 ^ 64) : (pointsI a).size = a.size := by
  unfold pointsI; rw [build_size, size_toNat hs]

theorem derivI_size_le (a : Array Float) (hs : a.size < 2 ^ 64) : (derivI a).size ≤ a.size := by
  unfold derivI
  split
  · simp
  · rename_i h0
    have hne : a.size ≠ 0 := fun h => h0 (by simp [h])
    rw [build_size, toNat_sub_one hs (by omega)]
    omega

theorem polySub_size (a b : Array Interval) (has : a.size < 2 ^ 64) (hbs : b.size < 2 ^ 64) :
    (polySub a b).size = max a.size b.size := by
  unfold polySub
  rw [build_size]
  rw [show max a.size.toUInt64 b.size.toUInt64 =
    if a.size.toUInt64 ≤ b.size.toUInt64 then b.size.toUInt64 else a.size.toUInt64 from rfl]
  by_cases h : a.size ≤ b.size
  · rw [ite_eq_left (by rw [UInt64.le_iff_toNat_le, size_toNat has, size_toNat hbs]; exact h),
      size_toNat hbs, max_eq_right h]
  · rw [ite_eq_right (by rw [UInt64.le_iff_toNat_le, size_toNat has, size_toNat hbs]; exact h),
      size_toNat has, max_eq_left (by omega)]

/-- The residual polynomial `p' - F(p)` of the floats `p` and `f`, enclosed by the interval
polynomial of `segmentStep`, with its size. -/
theorem residual_encloses (f p : Array Float) (hfs : f.size < 2 ^ 29) (hps : p.size < 2 ^ 29) :
    PolyEncloses (polySub (derivI p) (compose f (pointsI p)))
        ((poly p).derivative - composePoly f (poly p)) ∧
      (polySub (derivI p) (compose f (pointsI p))).size < 2 ^ 64 := by
  have hpi := pointsI_encloses p (by omega)
  have hpis := pointsI_size p (by omega)
  obtain ⟨hc, hcs⟩ := compose_encloses f hpi hfs (by omega)
  have hds := derivI_size_le p (by omega)
  have hbound : f.size * ((pointsI p).size + 1) < 2 ^ 59 := by
    rw [hpis]
    calc f.size * (p.size + 1) ≤ 2 ^ 29 * 2 ^ 29 := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 59 := by norm_num
  refine ⟨polySub_encloses (derivI_encloses p (by omega)) hc (by omega) (by omega), ?_⟩
  rw [polySub_size _ _ (by omega) (by omega)]
  omega

/-! ### One segment -/

/-- **One accepted segment.**  When `segmentStep f p h rad U` accepts, its bound `e` is finite and
below `rad`.  From every value that `U` encloses, a solution of `w' = F(w)` on `[0, h]` starts.
For every such solution, `|w s - p(s)| ≤ e` on `[0, h]`, and the returned interval encloses
`w h`. -/
theorem segmentStep_sound (f p : Array Float) (h rad : Float) (U : Interval)
    (hfs : f.size < 2 ^ 29) (hps : p.size < 2 ^ 29) (hp0 : 0 < p.size)
    (hok : (segmentStep f p h rad U).1 = true) :
    Finite (segmentStep f p h rad U).2.1.toBits ∧
      value (segmentStep f p h rad U).2.1.toBits < value rad.toBits ∧
      (∀ x0, Encloses U x0 → ∃ w : ℝ → ℝ, w 0 = x0 ∧ ∀ s ∈ Icc 0 (value h.toBits),
          HasDerivWithinAt w ((poly f).eval (w s)) (Icc 0 (value h.toBits)) s) ∧
      ∀ w : ℝ → ℝ, (∀ s ∈ Icc 0 (value h.toBits),
          HasDerivWithinAt w ((poly f).eval (w s)) (Icc 0 (value h.toBits)) s) →
        Encloses U (w 0) →
        (∀ s ∈ Icc 0 (value h.toBits),
          |w s - (poly p).eval s| ≤ value (segmentStep f p h rad U).2.1.toBits) ∧
        Encloses (segmentStep f p h rad U).2.2 (w (value h.toBits)) := by
  unfold segmentStep at hok ⊢
  dsimp only at hok ⊢
  set H := make 0.0 h with hH
  set Y := add (hornerI p H) (make (-rad) rad) with hY
  set Kd := abs (hornerDerivI f Y).2 with hKd
  set K := fmax Kd.hi kFloor with hK
  set rp := polySub (derivI p) (compose f (pointsI p)) with hrp
  set Ra := abs (evalI rp H) with hRa
  set D := abs (sub U (point p[(0 : UInt64).toNat]!)) with hD
  set em := expm1I (mul (point K) (point h)) with hem
  set G := add D (mul (add D (div (point Ra.hi) (point K))) em) with hG
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hKd0, hRa0⟩, hG0⟩, hlt⟩ := hok
  -- The tube and the domain `[0, h]`.
  obtain ⟨hd2, hKdC⟩ := abs_sound hKd0
  obtain ⟨hY0, -⟩ := (hornerDerivI_accepted f Y (by omega)).2 hd2
  obtain ⟨hV0, hM0, hYC⟩ := add_sound hY0
  obtain ⟨hH0, -⟩ := hornerI_accepted p H (by omega) hV0
  obtain ⟨-, hhf, h0h, hHC⟩ := make_sound hH0
  obtain ⟨-, hradf, hmr, hMC⟩ := make_sound hM0
  have hnegrad : value (-rad).toBits = -value rad.toBits := (neg_value hradf).2
  have hz := zero_lit_value
  have hh0 : 0 ≤ value h.toBits := by rw [hz.2] at h0h; exact h0h
  have hrad0 : 0 ≤ value rad.toBits := by rw [hnegrad] at hmr; linarith
  have hHs : ∀ s ∈ Icc 0 (value h.toBits), Contains H s := fun s hs =>
    hHC s (by rw [hz.2]; exact hs.1) hs.2
  have hYs : ∀ s ∈ Icc 0 (value h.toBits), ∀ e, |e| ≤ value rad.toBits →
      Contains Y ((poly p).eval s + e) := by
    intro s hs e he
    have h1 : Contains (hornerI p H) ((poly p).eval s) :=
      hornerI_encloses p H (by omega) (fun _ => hHs s hs) hV0
    have h2 : Contains (make (-rad) rad) e :=
      hMC e (by rw [hnegrad]; linarith [(abs_le.mp he).1]) (abs_le.mp he).2
    exact hYC _ _ h1 h2
  have hY00 := hYs 0 ⟨le_rfl, hh0⟩ 0 (by simpa using hrad0)
  have htube : ∀ s ∈ Icc 0 (value h.toBits), ∀ e, |e| ≤ value rad.toBits →
      (poly p).eval s + e ∈ Icc (value Y.lo.toBits) (value Y.hi.toBits) := fun s hs e he =>
    ⟨(hYs s hs e he).2.2.2.1, (hYs s hs e he).2.2.2.2⟩
  -- The Lipschitz constant.
  have hKdfin : Finite Kd.hi.toBits := by
    have hd := (hornerDerivI_encloses f Y (by omega) (fun _ => hY00)).2 hd2
    exact (hKdC _ hd).2.2.1
  obtain ⟨-, hKv⟩ := fmax_value hKdfin kFloor_value.1
  have hKpos : 0 < value K.toBits := by
    rw [hKv, kFloor_value.2]; exact lt_max_of_lt_right (by norm_num)
  have hlip : ∀ y ∈ Icc (value Y.lo.toBits) (value Y.hi.toBits),
      |(poly f).derivative.eval y| ≤ value K.toBits := by
    intro y hy
    have hYy : Contains Y y := contains_between hY00 hy.1 hy.2
    have hd := (hornerDerivI_encloses f Y (by omega) (fun _ => hYy)).2 hd2
    rw [hKv]
    exact (hKdC _ hd).2.2.2.2.trans (le_max_left _ _)
  -- The residual.
  obtain ⟨hrpE, hrps⟩ := residual_encloses f p hfs hps
  obtain ⟨he0, hRaC⟩ := abs_sound hRa0
  have hres : ∀ s ∈ Icc 0 (value h.toBits),
      |(poly p).derivative.eval s - (poly f).eval ((poly p).eval s)| ≤ value Ra.hi.toBits := by
    intro s hs
    have hev := evalI_encloses hrpE hrps (fun _ => hHs s hs) he0
    rw [Polynomial.eval_sub, eval_composePoly] at hev
    exact (hRaC _ hev).2.2.2.2
  -- The bound `G`.
  have hGfin : Finite G.hi.toBits := add_hi_finite hG0
  have hGlt : value G.hi.toBits < value rad.toBits := (lt_iff_value hGfin hradf).mp hlt
  have hgbx : ∀ x0, Encloses U x0 → gronwallBound |x0 - (poly p).eval 0| (value K.toBits)
      (value Ra.hi.toBits) (value h.toBits) ≤ value G.hi.toBits := by
    intro x0 hU
    have hDenc : Encloses D |x0 - (poly p).eval 0| := by
      rw [poly_eval_zero p hp0]
      exact encloses_abs (encloses_sub hU (encloses_point _))
    have hGenc : Encloses G (|x0 - (poly p).eval 0| + (|x0 - (poly p).eval 0| +
        value Ra.hi.toBits / value K.toBits) * (Real.exp (value K.toBits * value h.toBits) - 1)) :=
      encloses_add hDenc (encloses_mul (encloses_add hDenc (encloses_div (encloses_point _)
        (encloses_point _))) (encloses_expm1I (encloses_mul (encloses_point _) (encloses_point _))))
    rw [gronwallBound_of_K_ne_0 hKpos.ne']
    refine le_trans (le_of_eq ?_) (hGenc hG0).2.2.2.2
    field_simp
    ring
  refine ⟨hGfin, hGlt, fun x0 hU => segment_exists hKpos hh0 htube hlip hres le_rfl (hgbx x0 hU)
    hGlt, fun w hw hU => ?_⟩
  have hbound := segment_bound (F := poly f) (p := poly p) (w := w) hKpos hw htube hlip hres
    le_rfl (hgbx (w 0) hU) hGlt
  refine ⟨hbound, ?_⟩
  -- The enclosure at `h`.
  have hph : Encloses (hornerI p (point h)) ((poly p).eval (value h.toBits)) :=
    hornerI_encloses p _ (by omega) (encloses_point h)
  have hwh := hbound (value h.toBits) ⟨hh0, le_rfl⟩
  have hmk : Encloses (make (-G.hi) G.hi)
      (w (value h.toBits) - (poly p).eval (value h.toBits)) := fun hs => by
    obtain ⟨-, -, -, hc⟩ := make_sound hs
    have hneg := (neg_value hGfin).2
    exact hc _ (by rw [hneg]; linarith [(abs_le.mp hwh).1]) (abs_le.mp hwh).2
  have := encloses_add hph hmk
  rwa [add_sub_cancel] at this

/-! ### Solutions and segments -/

theorem Solves.mono {F : Polynomial ℝ} {u : ℝ → ℝ} {T T' : ℝ} (h : Solves F u T)
    (hT : T' ≤ T) : Solves F u T' := fun t ht =>
  (h t ⟨ht.1, ht.2.trans hT⟩).mono (Icc_subset_Icc_right hT)

/-- A solution on `[0, a + h]` shifted by `a` solves the equation on `[0, h]`. -/
theorem Solves.shift {F : Polynomial ℝ} {u : ℝ → ℝ} {a h : ℝ} (ha : 0 ≤ a)
    (hu : Solves F u (a + h)) :
    ∀ s ∈ Icc 0 h, HasDerivWithinAt (fun s => u (a + s)) (F.eval (u (a + s))) (Icc 0 h) s := by
  intro s hs
  have hd := hu (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmap : MapsTo (fun s => a + s) (Icc 0 h) (Icc 0 (a + h)) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hshift : HasDerivWithinAt (fun s => a + s) 1 (Icc 0 h) s :=
    ((hasDerivAt_id s).const_add a).hasDerivWithinAt
  have := hd.comp s hshift hmap
  rw [mul_one] at this
  exact this

theorem Solves.zero (F : Polynomial ℝ) (x0 : ℝ) : Solves F (fun _ => x0) 0 := fun _ _ =>
  HasFDerivWithinAt.of_subsingleton (by rw [Icc_self]; exact subsingleton_singleton)

/-- A solution on `[0, a]` followed by a solution on `[0, h]` that starts at its end value is a
solution on `[0, a + h]`: the two one-sided derivatives at `a` are both `F(u a)`. -/
theorem Solves.glue {F : Polynomial ℝ} {u w : ℝ → ℝ} {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hu : Solves F u a) (hw : ∀ s ∈ Icc 0 h, HasDerivWithinAt w (F.eval (w s)) (Icc 0 h) s)
    (hjoin : w 0 = u a) :
    Solves F (fun t => if t ≤ a then u t else w (t - a)) (a + h) := by
  set v : ℝ → ℝ := fun t => if t ≤ a then u t else w (t - a) with hv
  have hright : ∀ t ∈ Icc a (a + h), v t = w (t - a) := fun t ht => by
    by_cases hta : t ≤ a
    · have : t = a := le_antisymm hta ht.1
      subst this
      simp only [hv, le_refl, ite_true, sub_self, hjoin]
    · simp only [hv, hta, ite_false]
  have hleft : ∀ t ∈ Icc 0 a, v t = u t := fun t ht => by simp only [hv, ht.2, ite_true]
  intro t ht
  have hL : HasDerivWithinAt v (F.eval (v t)) (Icc 0 a) t := by
    by_cases h1 : t ≤ a
    · rw [hleft t ⟨ht.1, h1⟩]
      exact (hu t ⟨ht.1, h1⟩).congr_of_mem (fun x hx => hleft x hx) ⟨ht.1, h1⟩
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [closure_Icc]; exact fun hm => h1 hm.2)
  have hR : HasDerivWithinAt v (F.eval (v t)) (Icc a (a + h)) t := by
    by_cases h1 : a ≤ t
    · have hta : t ∈ Icc a (a + h) := ⟨h1, ht.2⟩
      have hs : t - a ∈ Icc 0 h := ⟨by linarith [hta.1], by linarith [hta.2]⟩
      have hmap : MapsTo (fun t => t - a) (Icc a (a + h)) (Icc 0 h) := fun x hx =>
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsh : HasDerivWithinAt (fun t => t - a) 1 (Icc a (a + h)) t :=
        ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
      have hc := (hw (t - a) hs).comp t hsh hmap
      rw [mul_one] at hc
      rw [hright t hta]
      exact hc.congr_of_mem (fun x hx => hright x hx) hta
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [closure_Icc]; exact fun hm => h1 hm.1)
  rw [← Icc_union_Icc_eq_Icc ha (by linarith : a ≤ a + h)]
  exact hL.union hR

theorem segment_size (c : Array Float) (n k : UInt64) : (segment c n k).size = n.toNat := by
  unfold segment; rw [build_size]

/-- The polynomial of the floats of segment `k` is the specification's `piece`. -/
theorem poly_segment (c : Array Float) (n k : UInt64)
    (hk : (k.toNat + 1) * n.toNat < 2 ^ 64) :
    poly (segment c n k) = piece c n.toNat k.toNat := by
  unfold poly piece
  rw [segment_size]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  unfold segment
  rw [build_get hi']
  have he : (k.toNat + 1) * n.toNat = k.toNat * n.toNat + n.toNat := by ring
  have h1 : (k * n).toNat = k.toNat * n.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hw : (k * n + UInt64.ofNat i).toNat = k.toNat * n.toNat + i := by
    rw [UInt64.toNat_add, h1, ofNat_toNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hw]

/-! ### The input test -/

theorem allFinite_iff (a : Array Float) (hs : a.size < 2 ^ 64) :
    allFinite a = true ↔ ∀ x ∈ a, Finite x.toBits := by
  unfold allFinite
  rw [loop_and_iff (P := fun i => finite a[i.toNat]!), size_toNat hs]
  constructor
  · intro H x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    have := H i hi
    rw [ofNat_toNat (by omega), getElem!_pos a i hi] at this
    exact (finite_iff _).mp this
  · intro H k hk
    rw [ofNat_toNat (by omega), getElem!_pos a k hk]
    exact (finite_iff _).mpr (H _ (Array.getElem_mem hk))

theorem finite_of_absBits {x : Float} (h : absBits x.toBits < 0x7FF0000000000000) :
    Finite x.toBits := (finite_iff x).mp (decide_eq_true h)

theorem absBits_of_finite {x : Float} (h : Finite x.toBits) :
    absBits x.toBits < 0x7FF0000000000000 := of_decide_eq_true ((finite_iff x).mpr h)

theorem zero_lt_iff_value {x : Float} (hx : Finite x.toBits) :
    (0.0 : Float) < x ↔ 0 < value x.toBits := by
  rw [lt_iff_value zero_lit_value.1 hx, zero_lit_value.2]

/-- The program's input test is `Valid`. -/
theorem valid_iff (f c : Array Float) (n : UInt64) (h lo hi rad : Float)
    (hfs : f.size < 2 ^ 64) (hcs : c.size < 2 ^ 64) :
    valid f c n h lo hi rad = true ↔ Valid f c n h lo hi rad := by
  have hn : (n != 0) = true ↔ 0 < n.toNat := by
    rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
  have hc : (c.size.toUInt64 != 0) = true ↔ 0 < c.size := by
    rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero, size_toNat hcs]; omega
  have hm : (c.size.toUInt64 % n == 0) = true ↔ c.size % n.toNat = 0 := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_mod, size_toNat hcs]
  unfold valid Valid
  simp only [Bool.and_eq_true, hn, hc, hm, allFinite_iff f hfs, allFinite_iff c hcs,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    have f6 := finite_of_absBits h6
    have f8 := finite_of_absBits h8
    have f9 := finite_of_absBits h9
    have f11 := finite_of_absBits h11
    exact ⟨h1, h2, h3, h4, h5, f6, (zero_lt_iff_value f6).mp h7, f8, f9,
      (le_iff_value f8 f9).mp h10, f11, (zero_lt_iff_value f11).mp h12⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, absBits_of_finite h6⟩,
      (zero_lt_iff_value h6).mpr h7⟩, absBits_of_finite h8⟩, absBits_of_finite h9⟩,
      (le_iff_value h8 h9).mpr h10⟩, absBits_of_finite h11⟩, (zero_lt_iff_value h11).mpr h12⟩

/-! ### The loop over the segments -/

/-- The state `(status, U, E)` of the checker's loop after `k` segments.  The status is 0 or 2.
`E` has at most `k` bounds, each meeting `SegmentClaim`, and fewer with status 2.  With status 0
it has `k` bounds, a solution on `[0, k h]` starts from every value of `[lo, hi]`, and `U` encloses
the value at `k h` of every such solution. -/
def LoopInv (f c : Array Float) (n : UInt64) (h lo hi rad : Float) (k : ℕ)
    (st : UInt64 × Interval × Array Float) : Prop :=
  (st.1 = 0 ∨ st.1 = 2) ∧ st.2.2.size ≤ k ∧ (st.1 = 2 → st.2.2.size < k) ∧
    (st.1 = 0 → st.2.2.size = k ∧
      (∀ x0 ∈ Icc (value lo.toBits) (value hi.toBits),
        ∃ u : ℝ → ℝ, u 0 = x0 ∧ Solves (poly f) u (k * value h.toBits)) ∧
      ∀ u : ℝ → ℝ, Solves (poly f) u (k * value h.toBits) →
        u 0 ∈ Icc (value lo.toBits) (value hi.toBits) →
        Encloses st.2.1 (u (k * value h.toBits))) ∧
    ∀ j < st.2.2.size, SegmentClaim f c n.toNat h lo hi rad j st.2.2[j]!

theorem loopInv_zero (f c : Array Float) (n : UInt64) (h lo hi rad : Float) :
    LoopInv f c n h lo hi rad 0 ((0 : UInt64), make lo hi, (#[] : Array Float)) := by
  refine ⟨Or.inl rfl, by simp, fun h2 => by simp at h2,
    fun _ => ⟨by simp, fun x0 _ => ⟨fun _ => x0, rfl, ?_⟩, fun u _ hu0 hs => ?_⟩,
    fun j hj => by simp at hj⟩
  · simp only [Nat.cast_zero, zero_mul]
    exact Solves.zero _ x0
  · obtain ⟨-, -, -, hc⟩ := make_sound hs
    simp only [Nat.cast_zero, zero_mul]
    exact hc _ hu0.1 hu0.2

theorem loopInv_step (f c : Array Float) (n : UInt64) (h lo hi rad : Float)
    (hfs : f.size < 2 ^ 29) (hn : 0 < n.toNat) (hn29 : n.toNat < 2 ^ 29)
    (hh : 0 ≤ value h.toBits) (hlohi : value lo.toBits ≤ value hi.toBits) (k : ℕ)
    (hk : (k + 1) * n.toNat < 2 ^ 64)
    (st : UInt64 × Interval × Array Float) (hst : LoopInv f c n h lo hi rad k st) :
    LoopInv f c n h lo hi rad (k + 1)
      (if st.1 == 0 then
        if (segmentStep f (segment c n (UInt64.ofNat k)) h rad st.2.1).1 then
          ((0 : UInt64), (segmentStep f (segment c n (UInt64.ofNat k)) h rad st.2.1).2.2,
            st.2.2.push (segmentStep f (segment c n (UInt64.ofNat k)) h rad st.2.1).2.1)
        else ((2 : UInt64), st.2.1, st.2.2)
      else st) := by
  obtain ⟨hs, hsz, hs2, h0, hcl⟩ := hst
  by_cases hs0 : st.1 = 0
  · rw [ite_eq_left (by simp [hs0])]
    obtain ⟨hsize, hexist, henc⟩ := h0 hs0
    have hk1 : k + 1 ≤ (k + 1) * n.toNat := Nat.le_mul_of_pos_right _ hn
    have hkw : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
    have hseg := poly_segment c n (UInt64.ofNat k) (by rw [hkw]; exact hk)
    rw [hkw] at hseg
    have hsegs := segment_size c n (UInt64.ofNat k)
    set r := segmentStep f (segment c n (UInt64.ofNat k)) h rad st.2.1 with hr
    have hkh : 0 ≤ (k : ℝ) * value h.toBits := mul_nonneg (Nat.cast_nonneg k) hh
    have hsplit : ((k + 1 : ℕ) : ℝ) * value h.toBits = k * value h.toBits + value h.toBits := by
      push_cast; ring
    by_cases hr1 : r.1 = true
    · rw [ite_eq_left hr1]
      obtain ⟨hfin, hlt, hex, hsound⟩ :=
        segmentStep_sound f _ h rad st.2.1 hfs (by rw [hsegs]; omega) (by rw [hsegs]; omega) hr1
      -- A solution on `[0, (k + 1) h]` from every initial value.
      have hexist' : ∀ x0 ∈ Icc (value lo.toBits) (value hi.toBits),
          ∃ u : ℝ → ℝ, u 0 = x0 ∧ Solves (poly f) u (((k + 1 : ℕ) : ℝ) * value h.toBits) := by
        intro x0 hx0
        obtain ⟨u, hu0, hu⟩ := hexist x0 hx0
        obtain ⟨w, hw0, hw⟩ := hex _ (henc u hu (by rw [hu0]; exact hx0))
        refine ⟨fun t => if t ≤ k * value h.toBits then u t else w (t - k * value h.toBits),
          ?_, ?_⟩
        · simp only [hkh, ite_true, hu0]
        · rw [hsplit]
          exact Solves.glue hkh hh hu hw hw0
      -- What the segment gives for every solution on `[0, (k + 1) h]`.
      have hsol : ∀ u : ℝ → ℝ, Solves (poly f) u (((k + 1 : ℕ) : ℝ) * value h.toBits) →
          u 0 ∈ Icc (value lo.toBits) (value hi.toBits) →
          (∀ s ∈ Icc 0 (value h.toBits),
            |u (k * value h.toBits + s) - (piece c n.toNat k).eval s| ≤ value r.2.1.toBits) ∧
          Encloses r.2.2 (u (((k + 1 : ℕ) : ℝ) * value h.toBits)) := by
        intro u hu hu0
        rw [hsplit] at hu ⊢
        have hw := Solves.shift hkh hu
        have hU : Encloses st.2.1 (u (k * value h.toBits + 0)) := by
          rw [add_zero]
          exact henc u (hu.mono (by linarith)) hu0
        obtain ⟨hb, he⟩ := hsound _ hw hU
        rw [← hseg]
        exact ⟨hb, he⟩
      have hnonneg : 0 ≤ value r.2.1.toBits := by
        obtain ⟨u, hu0, hu⟩ := hexist' _ ⟨le_rfl, hlohi⟩
        have := (hsol u hu (by rw [hu0]; exact ⟨le_rfl, hlohi⟩)).1 0 ⟨le_rfl, hh⟩
        exact (abs_nonneg _).trans this
      refine ⟨Or.inl rfl, by simp [hsize], fun h2 => by simp at h2,
        fun _ => ⟨by simp [hsize], hexist', fun u hu hu0 => (hsol u hu hu0).2⟩, fun j hj => ?_⟩
      rw [Array.size_push] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · rw [push_get_lt _ _ hj]; exact hcl j hj
      · subst hj
        rw [push_get_size]
        refine ⟨hfin, hnonneg, hlt, fun x0 hx0 => ?_, fun u hu hu0 s hs => ?_⟩
        · obtain ⟨u, hu0, hu⟩ := hexist' x0 hx0
          refine ⟨u, hu0, ?_⟩
          rw [hsize]
          push_cast at hu
          exact hu
        · rw [hsize] at hu ⊢
          exact (hsol u (by push_cast; exact hu) hu0).1 s hs
    · rw [ite_eq_right hr1]
      refine ⟨Or.inr rfl, ?_, fun _ => ?_, fun h2 => by simp at h2, hcl⟩
      · show st.2.2.size ≤ k + 1
        omega
      · show st.2.2.size < k + 1
        omega
  · rw [ite_eq_right (by simpa using hs0)]
    have h2 : st.1 = 2 := hs.resolve_left hs0
    exact ⟨hs, by omega, fun _ => by have := hs2 h2; omega, fun h0' => absurd h0' hs0, hcl⟩

/-- **The checker's result meets `Certified`.**  For arrays that fit in memory, `certify`
returns a status and bounds that meet the specification's claim. -/
theorem certify_certified (f c : Array Float) (n : UInt64) (h lo hi rad : Float)
    (hfs : f.size < 2 ^ 29) (hcs : c.size < 2 ^ 29) :
    Certified f c n h lo hi rad (certify f c n h lo hi rad).1 (certify f c n h lo hi rad).2 := by
  by_cases hv : valid f c n h lo hi rad = true
  · have hV := (valid_iff f c n h lo hi rad (by omega) (by omega)).mp hv
    obtain ⟨hn, hc0, hdiv, -, -, -, hhpos, -, -, hlohi, -, -⟩ := hV
    have hS : (c.size.toUInt64 / n).toNat = c.size / n.toNat := by
      rw [UInt64.toNat_div, size_toNat (by omega)]
    have hnc : n.toNat ≤ c.size := Nat.le_of_dvd hc0 (Nat.dvd_of_mod_eq_zero hdiv)
    have key := loop_induction (n := c.size.toUInt64 / n)
      (init := ((0 : UInt64), make lo hi, (#[] : Array Float)))
      (f := fun k st =>
        if st.1 == 0 then
          if (segmentStep f (segment c n k) h rad st.2.1).1 then
            ((0 : UInt64), (segmentStep f (segment c n k) h rad st.2.1).2.2,
              st.2.2.push (segmentStep f (segment c n k) h rad st.2.1).2.1)
          else ((2 : UInt64), st.2.1, st.2.2)
        else st)
      (LoopInv f c n h lo hi rad) (loopInv_zero f c n h lo hi rad)
      (fun k st hk hst => by
        rw [hS] at hk
        have hkn : (k + 1) * n.toNat ≤ c.size :=
          (Nat.mul_le_mul_right _ (by omega : k + 1 ≤ c.size / n.toNat)).trans
            (Nat.div_mul_le_self _ _)
        exact loopInv_step f c n h lo hi rad hfs hn (by omega) hhpos.le hlohi k (by omega) st hst)
    rw [hS] at key
    unfold certify
    rw [ite_eq_left hv]
    obtain ⟨hs, hsz, hs2, h0, hcl⟩ := key
    refine ⟨?_, ?_, ?_, ?_, hs2, hsz, hcl⟩
    · rcases hs with hs | hs
      · exact Or.inl hs
      · exact Or.inr (Or.inr hs)
    · refine ⟨fun h1 => ?_, fun h1 => absurd ((valid_iff f c n h lo hi rad (by omega)
        (by omega)).mp hv) h1⟩
      rcases hs with hs | hs <;> rw [hs] at h1 <;> exact absurd h1 (by decide)
    · intro h1
      rcases hs with hs | hs <;> rw [hs] at h1 <;> exact absurd h1 (by decide)
    · exact fun h0' => (h0 h0').1
  · unfold certify
    rw [ite_eq_right hv]
    refine ⟨Or.inr (Or.inl rfl), ⟨fun _ hV => hv ((valid_iff f c n h lo hi rad (by omega)
      (by omega)).mpr hV), fun _ => rfl⟩, fun _ => rfl, fun h0 => absurd h0 (by decide),
      fun h2 => absurd h2 (by decide), by simp, fun k hk => by simp at hk⟩

end Library.Numerics.Trajectory
