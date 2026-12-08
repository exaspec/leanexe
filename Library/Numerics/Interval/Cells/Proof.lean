module

public import Library.Numerics.Interval.Cells.Steps
public import Library.Numerics.Interval.Cells.RealProof
public import Library.Numerics.Interval.ArithEncloses
public import LeanExe.Dialect.Lemmas
public import LeanExe.Dialect.ArrayLemmas

@[expose] public section

/-!
The native programs against their relations.  `valid_iff` equates the program's check with
`Valid`.  `cellBounds_sound` follows from `part_sound` and `part_accepts` for each cell.
`regionBound_sound` keeps an invariant of the hull loop, `Hull`, and the cell that holds a point,
`cover_last`, is a cell that `used` selects.  `slope_sound` is the bound `|y| ≤ max (-lo) hi`.  The
arrays have fewer than `2^63` elements, so that the word sizes and indices equal the natural ones.
-/

namespace Library.Numerics.Interval.Cells

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval LeanExe.Dialect

set_option exponentiation.threshold 4096

/-! ### Indices -/

theorem idx {k : ℕ} (hk : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hk

theorem idx1 {k : ℕ} (hk : k + 1 < 2 ^ 64) : (UInt64.ofNat k + 1).toNat = k + 1 := by
  rw [UInt64.toNat_add, idx (by omega), UInt64.toNat_one]; exact Nat.mod_eq_of_lt hk

theorem size_word {xs : Array Float} (h : xs.size < 2 ^ 63) : xs.size.toUInt64.toNat = xs.size :=
  size_toUInt64 xs (by omega)

/-! ### The check of the input -/

theorem zero_le_iff {w : Float} (hw : Finite w.toBits) : (0.0 : Float) ≤ w ↔ 0 ≤ value w.toBits := by
  rw [le_iff_value zero_lit_value.1 hw, zero_lit_value.2]

theorem cellOk_iff {x lo hi m : Array Float} {k : ℕ} (hk : k + 1 < 2 ^ 64)
    (hx : Finite x[k]!.toBits) :
    cellOk x lo hi m (UInt64.ofNat k) = true ↔
      Finite x[k + 1]!.toBits ∧ val x k ≤ val x (k + 1) ∧ Finite lo[k]!.toBits ∧
        Finite hi[k]!.toBits ∧ val lo k ≤ val hi k ∧ Finite m[k]!.toBits ∧ 0 ≤ val m k := by
  unfold cellOk
  rw [idx (by omega), idx1 hk]
  simp only [Bool.and_eq_true]
  simp only [finite_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, (le_iff_value hx h1).mp h2, h3, h4, (le_iff_value h3 h4).mp h5, h6,
      (zero_le_iff h6).mp h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, (le_iff_value hx h1).mpr h2⟩, h3⟩, h4⟩, (le_iff_value h3 h4).mpr h5⟩, h6⟩,
      (zero_le_iff h6).mpr h7⟩

/-- The program's check is `Valid`. -/
theorem valid_iff {x lo hi m : Array Float} (hx : x.size < 2 ^ 63) (hlo : lo.size < 2 ^ 63)
    (hhi : hi.size < 2 ^ 63) (hm : m.size < 2 ^ 63) :
    valid x lo hi m = true ↔ Valid x lo hi m := by
  have hn := size_word hlo
  have sz : ∀ ys : Array Float, ys.size < 2 ^ 63 →
      ((ys.size.toUInt64 == lo.size.toUInt64) = true ↔ ys.size = lo.size) := by
    intro ys hys
    rw [beq_iff_eq, ← UInt64.toNat_inj, size_word hys, hn]
  have sx : (x.size.toUInt64 == lo.size.toUInt64 + 1) = true ↔ x.size = lo.size + 1 := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, size_word hx, UInt64.toNat_add, hn, UInt64.toNat_one,
      Nat.mod_eq_of_lt (by omega)]
  have s0 : (lo.size.toUInt64 != 0) = true ↔ 0 < lo.size := by
    rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, hn, UInt64.toNat_zero]; omega
  unfold valid
  simp only [Bool.and_eq_true]
  rw [s0, sx, sz hi hhi, sz m hm, loop_and_iff, hn, UInt64.toNat_zero, finite_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hpos, hxs⟩, hhs⟩, hms⟩, hx0⟩, hc⟩
    have fx : ∀ j ≤ lo.size, Finite x[j]!.toBits := by
      intro j hj
      induction j with
      | zero => exact hx0
      | succ j ih => exact ((cellOk_iff (by omega) (ih (by omega))).mp (hc j (by omega))).1
    refine ⟨hpos, hxs, hhs, hms, fx, fun i hi => ?_⟩
    obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := (cellOk_iff (by omega) (fx i hi.le)).mp (hc i hi)
    exact ⟨h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨hpos, hxs, hhs, hms, fx, hc⟩
    refine ⟨⟨⟨⟨⟨hpos, hxs⟩, hhs⟩, hms⟩, fx 0 (Nat.zero_le _)⟩, fun k hk => ?_⟩
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hc k hk
    exact (cellOk_iff (by omega) (fx k hk.le)).mpr ⟨fx (k + 1) hk, h2, h3, h4, h5, h6, h7⟩

/-! ### Cell enclosures -/

theorem part_finite {xl e l w s : Float} (h : (part xl e l w s).status = 0) :
    Finite (part xl e l w s).lo.toBits ∧ Finite (part xl e l w s).hi.toBits := by
  obtain ⟨-, -, hL, hH, eL, eH⟩ := part_accepted h
  rw [eL, eH]
  exact ⟨(sub_step hL).2.2.1, (add_step hH).2.2.1⟩

/-- The enclosure of cell `i` over `[x_i, e]` contains `f t` for every `t ∈ [x_i, e]` with
`e ≤ x_{i+1}`, for every `f` that meets the certificate. -/
theorem part_encloses {x lo hi m : Array Float} {f : ℝ → ℝ} (hf : Fits x lo hi m f)
    (hv : Valid x lo hi m) {i : ℕ} (hin : i < lo.size) {e : Float}
    (he : value x[i]!.toBits ≤ value e.toBits) (he1 : value e.toBits ≤ val x (i + 1))
    (h : (part x[i]! e lo[i]! hi[i]! m[i]!).status = 0) {t : ℝ} (h1 : val x i ≤ t)
    (h2 : t ≤ value e.toBits) :
    value (part x[i]! e lo[i]! hi[i]! m[i]!).lo.toBits ≤ f t ∧
      f t ≤ value (part x[i]! e lo[i]! hi[i]! m[i]!).hi.toBits := by
  have hM := (hv.2.2.2.2.2 i hin).2.2.2.2.2
  obtain ⟨-, -, -, hL, hH, -⟩ := part_sound h hM he
  obtain ⟨f1, f2⟩ := fits_encloses hf hin h1 (h2.trans he1)
  have hd : val m i * (t - val x i) ≤ val m i * (value e.toBits - val x i) :=
    mul_le_mul_of_nonneg_left (by linarith) hM
  unfold val at *
  constructor <;> linarith

theorem cellBounds_valid {x lo hi m : Array Float} (h : valid x lo hi m = true) :
    cellBounds x lo hi m =
      let es := LeanExe.build lo.size.toUInt64 fun i => cell x lo hi m i
      if LeanExe.loop lo.size.toUInt64 true fun i ok => ok && es[i.toNat]!.status == 0 then
        ⟨0, LeanExe.build lo.size.toUInt64 fun i => es[i.toNat]!.lo,
          LeanExe.build lo.size.toUInt64 fun i => es[i.toNat]!.hi⟩
      else ⟨3, #[], #[]⟩ := by
  unfold cellBounds
  rw [ite_eq_left h]

theorem cellBounds_sound {x lo hi m : Array Float} (hx : x.size < 2 ^ 63)
    (hlo : lo.size < 2 ^ 63) (hhi : hi.size < 2 ^ 63) (hm : m.size < 2 ^ 63) :
    CellBoundsSpec x lo hi m (cellBounds x lo hi m) := by
  have hn := size_word hlo
  have hvi := valid_iff hx hlo hhi hm
  by_cases hv : valid x lo hi m = true
  · have hV := hvi.mp hv
    obtain ⟨hpos, hxs, hhs, hms, fx, hc⟩ := hV
    have hes : ∀ k < lo.size,
        (LeanExe.build lo.size.toUInt64 fun i => cell x lo hi m i)[k]! =
          part x[k]! x[k + 1]! lo[k]! hi[k]! m[k]! := by
      intro k hk
      rw [build_get (by omega)]
      unfold cell
      rw [idx (by omega), idx1 (by omega)]
    have hloop : (LeanExe.loop lo.size.toUInt64 true fun i ok =>
          ok && (LeanExe.build lo.size.toUInt64 fun i => cell x lo hi m i)[i.toNat]!.status == 0) =
          true ↔ ∀ k < lo.size, (part x[k]! x[k + 1]! lo[k]! hi[k]! m[k]!).status = 0 := by
      rw [loop_and_iff, hn]
      refine forall_congr' fun k => imp_congr_right fun hk => ?_
      rw [idx (by omega), hes k hk, beq_iff_eq]
    rw [cellBounds_valid hv]
    dsimp only
    by_cases hl : (LeanExe.loop lo.size.toUInt64 true fun i ok =>
          ok && (LeanExe.build lo.size.toUInt64 fun i => cell x lo hi m i)[i.toNat]!.status == 0) =
          true
    · rw [ite_eq_left hl]
      have hall := hloop.mp hl
      refine ⟨Or.inl rfl, ⟨by simp, fun h => absurd ⟨hpos, hxs, hhs, hms, fx, hc⟩ h⟩,
        fun _ => ⟨⟨hpos, hxs, hhs, hms, fx, hc⟩, ?_, ?_, fun i hin => ?_⟩, fun _ _ => rfl⟩
      · rw [build_size, hn]
      · rw [build_size, hn]
      · have hrl : (LeanExe.build lo.size.toUInt64 fun i =>
            (LeanExe.build lo.size.toUInt64 fun i => cell x lo hi m i)[i.toNat]!.lo)[i]! =
            (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!).lo := by
          rw [build_get (by omega), idx (by omega), hes i hin]
        have hrh : (LeanExe.build lo.size.toUInt64 fun i =>
            (LeanExe.build lo.size.toUInt64 fun i => cell x lo hi m i)[i.toNat]!.hi)[i]! =
            (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!).hi := by
          rw [build_get (by omega), idx (by omega), hes i hin]
        dsimp only
        rw [hrl, hrh]
        obtain ⟨h1, -, -, -, -, h6⟩ := hc i hin
        refine ⟨part_sound (hall i hin) h6 h1, fun f hf t ht1 ht2 => ?_⟩
        exact part_encloses hf ⟨hpos, hxs, hhs, hms, fx, hc⟩ hin h1 le_rfl (hall i hin) ht1 ht2
    · rw [ite_eq_right hl]
      refine ⟨Or.inr (Or.inr rfl), ⟨by simp, fun h => absurd ⟨hpos, hxs, hhs, hms, fx, hc⟩ h⟩,
        fun h => absurd h (by decide), fun _ hmod => ?_⟩
      exfalso
      apply hl
      refine hloop.mpr fun k hk => ?_
      obtain ⟨hmx, hmc⟩ := hmod
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc k hk
      obtain ⟨b1, b2, b3⟩ := hmc k hk
      exact part_accepts (fx k hk.le) (fx (k + 1) hk) h2 h3 h5 (hmx k hk.le) (hmx (k + 1) hk)
        (by unfold val at h6 b1; rw [abs_of_nonneg h6]; exact b1) b2 b3
  · unfold cellBounds
    rw [ite_eq_right hv]
    have hnv : ¬Valid x lo hi m := fun h => hv (hvi.mpr h)
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => hnv, fun _ => rfl⟩, fun h => absurd h (by decide),
      fun h => absurd h hnv⟩

/-! ### The bound over a query -/

/-- The cell of a point of `[x_0, x_n]`: the last cell whose left node lies at or below it. -/
theorem cover_last {x : Array Float} {n : ℕ} (hn : 0 < n)
    (hx : ∀ i < n, val x i ≤ val x (i + 1)) {t : ℝ} (h0 : val x 0 ≤ t) (h1 : t ≤ val x n) :
    ∃ c < n, val x c ≤ t ∧ t ≤ val x (c + 1) ∧ (c + 1 < n → t < val x (c + 1)) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, Nat.zero_lt_one, h0, h1, fun h => absurd h (lt_irrefl 1)⟩
    · by_cases ht : t < val x n
      · obtain ⟨c, hc, hc1, hc2, hc3⟩ :=
          ih hpos (fun i hi => hx i (Nat.lt_succ_of_lt hi)) ht.le
        refine ⟨c, Nat.lt_succ_of_lt hc, hc1, hc2, fun h => ?_⟩
        rcases Nat.lt_or_ge (c + 1) n with h' | h'
        · exact hc3 h'
        · have : c + 1 = n := by omega
          rw [this]; exact ht
      · exact ⟨n, Nat.lt_succ_self n, not_lt.mp ht, h1, fun h => absurd h (lt_irrefl _)⟩

theorem used_iff {x : Array Float} {N : UInt64} {n c : ℕ} {a b : Float} (hN : N.toNat = n)
    (hn : n < 2 ^ 63) (hc : c < n) (fxc : Finite x[c]!.toBits) (fxc1 : Finite x[c + 1]!.toBits)
    (fa : Finite a.toBits) (fb : Finite b.toBits) :
    used x N (UInt64.ofNat c) a b = true ↔
      val x c ≤ value b.toBits ∧ (value a.toBits < val x (c + 1) ∨ c + 1 = n) := by
  unfold used
  rw [idx (by omega), idx1 (by omega)]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [le_iff_value fxc fb, lt_iff_value fa fxc1, ← UInt64.toNat_inj, idx1 (by omega), hN]
  rfl

theorem query_iff {x : Array Float} {N : UInt64} {n : ℕ} {a b : Float} (hN : N.toNat = n)
    (f0 : Finite x[0]!.toBits) (fn : Finite x[n]!.toBits) :
    (finite a && finite b && decide (x[(0 : UInt64).toNat]! ≤ a) && decide (a ≤ b) &&
      decide (b ≤ x[N.toNat]!)) = true ↔ QueryOk x n a b := by
  rw [hN, UInt64.toNat_zero]
  simp only [Bool.and_eq_true]
  simp only [finite_iff]
  simp only [decide_eq_true_eq]
  unfold QueryOk val
  constructor
  · rintro ⟨⟨⟨⟨fa, fb⟩, h1⟩, h2⟩, h3⟩
    exact ⟨fa, fb, (le_iff_value f0 fa).mp h1, (le_iff_value fa fb).mp h2,
      (le_iff_value fb fn).mp h3⟩
  · rintro ⟨fa, fb, h1, h2, h3⟩
    exact ⟨⟨⟨⟨fa, fb⟩, (le_iff_value f0 fa).mpr h1⟩, (le_iff_value fa fb).mpr h2⟩,
      (le_iff_value fb fn).mpr h3⟩

/-- The enclosure that `regionBound` computes for cell `i`. -/
def pt (x lo hi m : Array Float) (b : Float) (i : UInt64) : Enclosure :=
  part x[i.toNat]! (fmin b x[(i + 1).toNat]!) lo[i.toNat]! hi[i.toNat]! m[i.toNat]!

theorem merge_cases (s c : Enclosure) :
    (s.status = 3 ∧ merge s c = s) ∨ (s.status ≠ 3 ∧ c.status ≠ 0 ∧ merge s c = c) ∨
      (s.status ≠ 3 ∧ c.status = 0 ∧ s.status = 0 ∧
        merge s c = ⟨0, fmin s.lo c.lo, fmax s.hi c.hi⟩) ∨
      (s.status ≠ 3 ∧ c.status = 0 ∧ s.status ≠ 0 ∧ merge s c = c) := by
  unfold merge
  by_cases h3 : s.status = 3
  · left; simp [h3]
  · by_cases hc : c.status = 0
    · by_cases h0 : s.status = 0
      · right; right; left; simp [hc, h0]
      · right; right; right; simp [h3, hc, h0]
    · right; left; simp [h3, hc]

theorem fmin_eq (p q : Float) : fmin p q = p ∨ fmin p q = q := by
  unfold fmin; split <;> simp

theorem fmax_eq (p q : Float) : fmax p q = p ∨ fmax p q = q := by
  unfold fmax; split <;> simp

/-- The invariant of the hull loop after `k` cells: status 4 while no cell was used, status 3
after an overflow of a used cell, and for status 0 finite ends at or beyond those of every used
cell, each equal to the end of a used cell. -/
def Hull (x lo hi m : Array Float) (N : UInt64) (a b : Float) (k : ℕ) (acc : Enclosure) : Prop :=
  (acc.status = 0 ∨ acc.status = 3 ∨ acc.status = 4) ∧
  (acc.status = 4 → ∀ i < k, used x N (UInt64.ofNat i) a b = false) ∧
  (acc.status = 3 → ∃ i < k, used x N (UInt64.ofNat i) a b = true ∧
    (pt x lo hi m b (UInt64.ofNat i)).status ≠ 0) ∧
  (acc.status = 0 → Finite acc.lo.toBits ∧ Finite acc.hi.toBits ∧
    (∀ i < k, used x N (UInt64.ofNat i) a b = true →
      (pt x lo hi m b (UInt64.ofNat i)).status = 0 ∧
        value acc.lo.toBits ≤ value (pt x lo hi m b (UInt64.ofNat i)).lo.toBits ∧
        value (pt x lo hi m b (UInt64.ofNat i)).hi.toBits ≤ value acc.hi.toBits) ∧
    (∃ i < k, used x N (UInt64.ofNat i) a b = true ∧
      (pt x lo hi m b (UInt64.ofNat i)).status = 0 ∧ acc.lo = (pt x lo hi m b (UInt64.ofNat i)).lo) ∧
    (∃ i < k, used x N (UInt64.ofNat i) a b = true ∧
      (pt x lo hi m b (UInt64.ofNat i)).status = 0 ∧ acc.hi = (pt x lo hi m b (UInt64.ofNat i)).hi))

theorem hull_zero (x lo hi m : Array Float) (N : UInt64) (a b : Float) :
    Hull x lo hi m N a b 0 ⟨4, 0.0, 0.0⟩ :=
  ⟨Or.inr (Or.inr rfl), fun _ i hi => absurd hi (Nat.not_lt_zero i),
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem hull_step {x lo hi m : Array Float} {N : UInt64} {a b : Float} {k : ℕ} {s : Enclosure}
    (h : Hull x lo hi m N a b k s) :
    Hull x lo hi m N a b (k + 1)
      (if used x N (UInt64.ofNat k) a b then merge s (pt x lo hi m b (UInt64.ofNat k)) else s) := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  by_cases hu : used x N (UInt64.ofNat k) a b = true
  · rw [ite_eq_left hu]
    set c := pt x lo hi m b (UInt64.ofNat k)
    have hcs := part_status (x[(UInt64.ofNat k).toNat]!)
      (fmin b x[(UInt64.ofNat k + 1).toNat]!) lo[(UInt64.ofNat k).toNat]!
      hi[(UInt64.ofNat k).toNat]! m[(UInt64.ofNat k).toNat]!
    change c.status = 0 ∨ c.status = 3 at hcs
    rcases merge_cases s c with ⟨h3, e⟩ | ⟨h3, hc0, e⟩ | ⟨h3, hc0, h0, e⟩ | ⟨h3, hc0, h0, e⟩
    · rw [e]
      refine ⟨ha, fun h4 => absurd (h3.symm.trans h4) (by decide), fun _ => ?_,
        fun h0 => absurd (h3.symm.trans h0) (by decide)⟩
      obtain ⟨i, hi, hiu, his⟩ := hc h3
      exact ⟨i, Nat.lt_succ_of_lt hi, hiu, his⟩
    · rw [e]
      have c3 : c.status = 3 := hcs.resolve_left hc0
      exact ⟨Or.inr (Or.inl c3), fun h4 => absurd (c3.symm.trans h4) (by decide),
        fun _ => ⟨k, Nat.lt_succ_self k, hu, hc0⟩, fun h0 => absurd h0 hc0⟩
    · rw [e]
      obtain ⟨fsl, fsh, hall, ⟨il, hil, hilu, hils, hile⟩, ⟨ih, hih, hihu, hihs, hihe⟩⟩ := hd h0
      have hcf : Finite c.lo.toBits ∧ Finite c.hi.toBits := part_finite hc0
      obtain ⟨fcl, fch⟩ := hcf
      obtain ⟨fml, vml⟩ := fmin_value fsl fcl
      obtain ⟨fmh, vmh⟩ := fmax_value fsh fch
      refine ⟨Or.inl rfl, fun h => by simp at h, fun h => by simp at h,
        fun _ => ⟨fml, fmh, fun i hi hiu => ?_, ?_, ?_⟩⟩
      · dsimp only
        rw [vml, vmh]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · obtain ⟨p1, p2, p3⟩ := hall i hi hiu
          exact ⟨p1, (min_le_left _ _).trans p2, p3.trans (le_max_left _ _)⟩
        · exact ⟨hc0, min_le_right _ _, le_max_right _ _⟩
      · rcases fmin_eq s.lo c.lo with e' | e'
        · exact ⟨il, Nat.lt_succ_of_lt hil, hilu, hils, by dsimp only; rw [e', hile]⟩
        · exact ⟨k, Nat.lt_succ_self k, hu, hc0, by dsimp only; rw [e']⟩
      · rcases fmax_eq s.hi c.hi with e' | e'
        · exact ⟨ih, Nat.lt_succ_of_lt hih, hihu, hihs, by dsimp only; rw [e', hihe]⟩
        · exact ⟨k, Nat.lt_succ_self k, hu, hc0, by dsimp only; rw [e']⟩
    · rw [e]
      have s4 : s.status = 4 := by
        rcases ha with h | h | h
        · exact absurd h h0
        · exact absurd h h3
        · exact h
      have hnone := hb s4
      have hcf : Finite c.lo.toBits ∧ Finite c.hi.toBits := part_finite hc0
      obtain ⟨fcl, fch⟩ := hcf
      refine ⟨Or.inl hc0, fun h4 => absurd (hc0.symm.trans h4) (by decide),
        fun h3' => absurd (hc0.symm.trans h3') (by decide), fun _ => ⟨fcl, fch, ?_,
          ⟨k, Nat.lt_succ_self k, hu, hc0, rfl⟩, ⟨k, Nat.lt_succ_self k, hu, hc0, rfl⟩⟩⟩
      intro i hi hiu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [hnone i hi] at hiu; exact absurd hiu (by decide)
      · exact ⟨hc0, le_rfl, le_rfl⟩
  · have hf : used x N (UInt64.ofNat k) a b = false := by simpa using hu
    rw [ite_eq_right hu]
    refine ⟨ha, fun h4 i hi => ?_, fun h3 => ?_, fun h0 => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hb h4 i hi
      · exact hf
    · obtain ⟨i, hi, hiu, his⟩ := hc h3
      exact ⟨i, Nat.lt_succ_of_lt hi, hiu, his⟩
    · obtain ⟨fsl, fsh, hall, ⟨il, hil, hilu, hils, hile⟩, ⟨ih, hih, hihu, hihs, hihe⟩⟩ := hd h0
      refine ⟨fsl, fsh, fun i hi hiu => ?_, ⟨il, Nat.lt_succ_of_lt hil, hilu, hils, hile⟩,
        ⟨ih, Nat.lt_succ_of_lt hih, hihu, hihs, hihe⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hall i hi hiu
      · rw [hf] at hiu; exact absurd hiu (by decide)

theorem regionBound_loop (x lo hi m : Array Float) (a b : Float) :
    Hull x lo hi m lo.size.toUInt64 a b lo.size.toUInt64.toNat
      (LeanExe.loop lo.size.toUInt64 ⟨4, 0.0, 0.0⟩ fun i acc =>
        if used x lo.size.toUInt64 i a b then
          merge acc (part x[i.toNat]! (fmin b x[(i + 1).toNat]!) lo[i.toNat]! hi[i.toNat]!
            m[i.toNat]!)
        else acc) :=
  loop_induction (Hull x lo hi m lo.size.toUInt64 a b) (hull_zero x lo hi m _ a b)
    fun _ _ _ h => hull_step h

/-- The cell of `pt` in natural indices. -/
theorem pt_eq {x lo hi m : Array Float} {b : Float} {i : ℕ} (hin : i + 1 < 2 ^ 64) :
    pt x lo hi m b (UInt64.ofNat i) = part x[i]! (fmin b x[i + 1]!) lo[i]! hi[i]! m[i]! := by
  unfold pt; rw [idx (by omega), idx1 hin]

theorem regionBound_sound {x lo hi m : Array Float} {a b : Float} (hx : x.size < 2 ^ 63)
    (hlo : lo.size < 2 ^ 63) (hhi : hi.size < 2 ^ 63) (hm : m.size < 2 ^ 63) :
    RegionBoundSpec x lo hi m a b (regionBound x lo hi m a b) := by
  have hn := size_word hlo
  have hvi := valid_iff hx hlo hhi hm
  by_cases hv : valid x lo hi m = true
  · have hV := hvi.mp hv
    obtain ⟨hpos, hxs, hhs, hms, fx, hc⟩ := hV
    have hV : Valid x lo hi m := ⟨hpos, hxs, hhs, hms, fx, hc⟩
    have hq := query_iff (a := a) (b := b) hn (fx 0 (Nat.zero_le _)) (fx lo.size le_rfl)
    unfold regionBound
    rw [ite_eq_left hv]
    dsimp only
    by_cases hqb : (finite a && finite b && decide (x[(0 : UInt64).toNat]! ≤ a) &&
        decide (a ≤ b) && decide (b ≤ x[lo.size.toUInt64.toNat]!)) = true
    · rw [ite_eq_left hqb]
      have hQ := hq.mp hqb
      obtain ⟨fa, fb, qa, qab, qb⟩ := hQ
      have hQ : QueryOk x lo.size a b := ⟨fa, fb, qa, qab, qb⟩
      have hord : ∀ i < lo.size, val x i ≤ val x (i + 1) := fun i hi => (hc i hi).1
      have hH := regionBound_loop x lo hi m a b
      rw [hn] at hH
      set r := LeanExe.loop lo.size.toUInt64 (⟨4, 0.0, 0.0⟩ : Enclosure) fun i acc =>
        if used x lo.size.toUInt64 i a b then
          merge acc (part x[i.toNat]! (fmin b x[(i + 1).toNat]!) lo[i.toNat]! hi[i.toNat]!
            m[i.toNat]!)
        else acc
      obtain ⟨ha, hb4, hb3, hb0⟩ := hH
      have huse : ∀ c < lo.size, used x lo.size.toUInt64 (UInt64.ofNat c) a b = true ↔
          val x c ≤ value b.toBits ∧ (value a.toBits < val x (c + 1) ∨ c + 1 = lo.size) :=
        fun c hc' => used_iff hn hlo hc' (fx c hc'.le) (fx (c + 1) hc') fa fb
      -- the cell of a point of the query is used
      have hcell : ∀ t, value a.toBits ≤ t → t ≤ value b.toBits →
          ∃ c < lo.size, used x lo.size.toUInt64 (UInt64.ofNat c) a b = true ∧
            val x c ≤ t ∧ t ≤ val x (c + 1) := by
        intro t h1 h2
        obtain ⟨c, hc', c1, c2, c3⟩ := cover_last hpos hord (qa.trans h1) (h2.trans qb)
        refine ⟨c, hc', (huse c hc').mpr ⟨c1.trans h2, ?_⟩, c1, c2⟩
        rcases Nat.lt_or_ge (c + 1) lo.size with h | h
        · exact Or.inl (lt_of_le_of_lt h1 (c3 h))
        · exact Or.inr (by omega)
      have hnot4 : r.status ≠ 4 := by
        intro h4
        obtain ⟨c, hc', hu, -⟩ := hcell (value a.toBits) le_rfl qab
        rw [hb4 h4 c hc'] at hu
        exact absurd hu (by decide)
      have hmeets : ∀ c < lo.size, used x lo.size.toUInt64 (UInt64.ofNat c) a b = true →
          Selected x lo.size c (value a.toBits) (value b.toBits) :=
        fun c hc' hu => (huse c hc').mp hu
      -- the right end of the part of cell c
      have hend : ∀ c < lo.size, used x lo.size.toUInt64 (UInt64.ofNat c) a b = true →
          Finite (fmin b x[c + 1]!).toBits ∧
          value (fmin b x[c + 1]!).toBits = min (value b.toBits) (val x (c + 1)) ∧
          value x[c]!.toBits ≤ value (fmin b x[c + 1]!).toBits := by
        intro c hc' hu
        obtain ⟨fe, ve⟩ := fmin_value fb (fx (c + 1) hc')
        refine ⟨fe, ve, ?_⟩
        rw [ve]
        exact le_min ((huse c hc').mp hu).1 (hc c hc').1
      have hs0 : r.status = 0 ∨ r.status = 3 := by
        rcases ha with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hnot4
      refine ⟨?_, ⟨?_, fun h => absurd hV h⟩, ⟨?_, fun h => absurd hQ h.2⟩, fun h0 => ?_,
        fun _ _ hmod => ?_⟩
      · rcases hs0 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      · intro h1; rcases hs0 with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
      · intro h2; rcases hs0 with h | h <;> rw [h] at h2 <;> exact absurd h2 (by decide)
      · obtain ⟨fl, fh, hall, ⟨il, hil, hilu, hils, hile⟩, ⟨ih, hih, hihu, hihs, hihe⟩⟩ := hb0 h0
        refine ⟨hV, hQ, fl, fh, ?_, fun f hf t h1 h2 => ?_, fun i hin hsel => ?_,
          ⟨il, hil, hmeets il hil hilu, ?_⟩, ⟨ih, hih, hmeets ih hih hihu, ?_⟩⟩
        · obtain ⟨-, p1, p2⟩ := hall il hil hilu
          rw [pt_eq (by omega)] at hils p1 p2
          obtain ⟨-, -, ce⟩ := hend il hil hilu
          obtain ⟨-, -, -, n1, n2, -⟩ := part_sound hils (hc il hil).2.2.2.2.2 ce
          have hd0 : 0 ≤ value (fmin b x[il + 1]!).toBits - value x[il]!.toBits := sub_nonneg.mpr ce
          have hmd := mul_nonneg (hc il hil).2.2.2.2.2 hd0
          have hlh := (hc il hil).2.2.2.1
          unfold val at hmd hlh
          linarith
        · obtain ⟨c, hc', hu, c1, c2⟩ := hcell t h1 h2
          obtain ⟨p0, p1, p2⟩ := hall c hc' hu
          rw [pt_eq (by omega)] at p0 p1 p2
          obtain ⟨fe, ve, ce⟩ := hend c hc' hu
          have ht : t ≤ value (fmin b x[c + 1]!).toBits := by rw [ve]; exact le_min h2 c2
          obtain ⟨e1, e2⟩ := part_encloses hf hV hc' ce (by rw [ve]; exact min_le_right _ _) p0
            c1 ht
          exact ⟨p1.trans e1, e2.trans p2⟩
        · have hiu := (huse i hin).mpr hsel
          obtain ⟨p0, p1, p2⟩ := hall i hin hiu
          rw [pt_eq (by omega)] at p0 p1 p2
          obtain ⟨fe, ve, ce⟩ := hend i hin hiu
          obtain ⟨-, -, -, n1, n2, -⟩ := part_sound p0 (hc i hin).2.2.2.2.2 ce
          rw [ve] at n1 n2
          exact ⟨p1.trans n1, n2.trans p2⟩
        · rw [hile, pt_eq (by omega)]
          rw [pt_eq (by omega)] at hils
          obtain ⟨fe, ve, ce⟩ := hend il hil hilu
          have hN := part_sound hils (hc il hil).2.2.2.2.2 ce
          rw [ve] at hN
          exact hN.2.2.1
        · rw [hihe, pt_eq (by omega)]
          rw [pt_eq (by omega)] at hihs
          obtain ⟨fe, ve, ce⟩ := hend ih hih hihu
          have hN := part_sound hihs (hc ih hih).2.2.2.2.2 ce
          rw [ve] at hN
          exact hN.2.2.2.2.2
      · rcases hs0 with h | h
        · exact h
        · exfalso
          obtain ⟨i, hin, hiu, his⟩ := hb3 h
          apply his
          rw [pt_eq (by omega)]
          obtain ⟨hmx, hmc⟩ := hmod
          obtain ⟨-, h2, h3, -, h5, h6⟩ := hc i hin
          obtain ⟨b1, b2, b3⟩ := hmc i hin
          obtain ⟨fe, ve, -⟩ := hend i hin hiu
          have hb : |value b.toBits| ≤ 2 ^ 440 := by
            have l0 := (abs_le.mp (hmx 0 (Nat.zero_le _))).1
            have ln := (abs_le.mp (hmx lo.size le_rfl)).2
            unfold val at l0 ln qa qb
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have he : |value (fmin b x[i + 1]!).toBits| ≤ 2 ^ 440 := by
            rcases fmin_eq b x[i + 1]! with e | e <;> rw [e]
            · exact hb
            · exact hmx (i + 1) hin
          exact part_accepts (fx i hin.le) fe h2 h3 h5 (hmx i hin.le) he
            (by unfold val at h6 b1; rw [abs_of_nonneg h6]; exact b1) b2 b3
    · rw [ite_eq_right hqb]
      have hnq : ¬QueryOk x lo.size a b := fun h => hqb (hq.mpr h)
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), ⟨fun h => absurd h (by decide), fun h => absurd hV h⟩,
        ⟨fun _ => ⟨hV, hnq⟩, fun _ => rfl⟩, fun h => absurd h (by decide),
        fun _ h => absurd h hnq⟩
  · unfold regionBound
    rw [ite_eq_right hv]
    have hnv : ¬Valid x lo hi m := fun h => hv (hvi.mpr h)
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => hnv, fun _ => rfl⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h.1 hnv⟩, fun h => absurd h (by decide),
      fun h => absurd h hnv⟩

/-! ### The slope bound of a derivative interval -/

theorem neg_one_value : value (-1.0 : Float).toBits = -1 := by
  rw [(neg_value one_value.1).2, one_value.2]

theorem proper_iff (d : Interval) :
    (d.status == 0 && finite d.lo && finite d.hi && decide (d.lo ≤ d.hi)) = true ↔ Proper d := by
  simp only [Bool.and_eq_true]
  simp only [finite_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  unfold Proper
  constructor
  · rintro ⟨⟨⟨hs, fl⟩, fh⟩, hle⟩
    exact ⟨hs, fl, fh, (le_iff_value fl fh).mp hle⟩
  · rintro ⟨hs, fl, fh, hle⟩
    exact ⟨⟨⟨hs, fl⟩, fh⟩, (le_iff_value fl fh).mpr hle⟩

theorem slope_sound (d : Interval) : SlopeSpec d (slope d) := by
  unfold slope SlopeSpec
  constructor
  · intro hp
    rw [ite_eq_left ((proper_iff d).mpr hp)]
    obtain ⟨-, fl, fh, -⟩ := hp
    obtain ⟨fn, vn⟩ := neg_value fl
    obtain ⟨fm, vm⟩ := fmax_value fn fh
    rw [vn] at vm
    refine ⟨fm, vm, fun y hy => ?_⟩
    rw [vm]
    obtain ⟨-, -, -, h1, h2⟩ := hy
    exact abs_le.mpr ⟨by linarith [le_max_left (-value d.lo.toBits) (value d.hi.toBits)],
      h2.trans (le_max_right _ _)⟩
  · intro hp
    rw [ite_eq_right fun h => hp ((proper_iff d).mp h)]
    exact neg_one_value

end Library.Numerics.Interval.Cells
