module

public import Library.Numerics.Interval.Cells.Proof

@[expose] public section

/-!
The spread against its relation.  The width of an accepted cell enclosure `[L, U]`, rounded
upward, is at least `U - L`, which `part_sound` places at or above `cellSpread` and within the two
allowances `slack` above it (`width_cell`).  The loop keeps the largest width so far, `Widest`,
and `cover` with `fits_sep` turns the bound of every cell into the bound of `|f t - g t|` on
`[x_0, x_n]`.
-/

namespace Library.Numerics.Interval.Cells

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval LeanExe.Dialect

set_option exponentiation.threshold 4096

/-- The bound of one cell's width: `cellSpread` plus the two allowances, rounded upward. -/
noncomputable def widthBound (x lo hi m : Array Float) (i : ℕ) : ℝ :=
  (cellSpread x lo hi m i + slack (val lo i) (val m i) (val x (i + 1) - val x i) +
    slack (val hi i) (val m i) (val x (i + 1) - val x i)) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074

theorem width_eq {e : Enclosure} (h : (width e).status = 0) :
    e.status = 0 ∧ (outSub true e.hi e.lo).status = 0 ∧
      (width e).value = (outSub true e.hi e.lo).value := by
  unfold width at h ⊢
  by_cases he : (e.status == 0) = true
  · rw [ite_eq_left he] at h ⊢
    dsimp only at h ⊢
    by_cases hw : ((outSub true e.hi e.lo).status == 0) = true
    · rw [ite_eq_left hw]
      exact ⟨beq_iff_eq.mp he, beq_iff_eq.mp hw, rfl⟩
    · rw [ite_eq_right hw] at h; exact absurd h (by decide)
  · rw [ite_eq_right he] at h; exact absurd h (by decide)

theorem width_ok {e : Enclosure} (he : e.status = 0) (hw : (outSub true e.hi e.lo).status = 0) :
    (width e).status = 0 := by
  unfold width
  rw [ite_eq_left (by rw [beq_iff_eq]; exact he)]
  dsimp only
  rw [ite_eq_left (by rw [beq_iff_eq]; exact hw)]

theorem widest_eq {a w : Spread} (h : (widest a w).status = 0) :
    a.status = 0 ∧ w.status = 0 ∧ (widest a w).value = fmax a.value w.value := by
  unfold widest at h ⊢
  by_cases hc : (a.status == 0 && w.status == 0) = true
  · rw [ite_eq_left hc]
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
    exact ⟨hc.1, hc.2, rfl⟩
  · rw [ite_eq_right hc] at h; exact absurd h (by decide)

theorem widest_ok {a w : Spread} (ha : a.status = 0) (hw : w.status = 0) :
    (widest a w).status = 0 := by
  unfold widest
  rw [ite_eq_left (by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact ⟨ha, hw⟩)]

theorem widest_status (a w : Spread) : (widest a w).status = 0 ∨ (widest a w).status = 3 := by
  unfold widest; split <;> simp

theorem cell_eq {x lo hi m : Array Float} {k : ℕ} (hk : k + 1 < 2 ^ 64) :
    cell x lo hi m (UInt64.ofNat k) = part x[k]! x[k + 1]! lo[k]! hi[k]! m[k]! := by
  unfold cell
  rw [idx (by omega), idx1 hk]

/-- An accepted width of an accepted cell enclosure lies between `cellSpread` and `widthBound`. -/
theorem width_cell {x lo hi m : Array Float} (hv : Valid x lo hi m) {i : ℕ} (hin : i < lo.size)
    (h : (width (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!)).status = 0) :
    Finite (width (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!)).value.toBits ∧
      cellSpread x lo hi m i ≤ value (width (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!)).value.toBits ∧
      value (width (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!)).value.toBits ≤
        widthBound x lo hi m i := by
  obtain ⟨hp, hw, ev⟩ := width_eq h
  rw [ev]
  obtain ⟨h1, -, -, hord, -, h6⟩ := hv.2.2.2.2.2 i hin
  obtain ⟨-, -, nL1, nL2, nU1, nU2⟩ := part_sound hp h6 h1
  obtain ⟨-, -, fw, sw, dw⟩ := sub_step hw
  simp only [ite_true] at sw
  set U := value (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!).hi.toBits
  set L := value (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!).lo.toBits
  have hd : 0 ≤ val x (i + 1) - val x i := sub_nonneg.mpr h1
  have hMd : 0 ≤ val m i * (val x (i + 1) - val x i) := mul_nonneg h6 hd
  unfold val at hord
  have hUL : 0 ≤ U - L := by unfold val at hMd; linarith
  rw [abs_of_nonneg hUL] at dw
  refine ⟨fw, ?_, ?_⟩
  · unfold cellSpread val at *
    linarith
  · unfold widthBound cellSpread val at *
    have := (abs_le.mp dw).2
    have hb : U - L ≤ value hi[i]!.toBits - value lo[i]!.toBits +
        2 * value m[i]!.toBits * (value x[i + 1]!.toBits - value x[i]!.toBits) +
        slack (value lo[i]!.toBits) (value m[i]!.toBits) (value x[i + 1]!.toBits - value x[i]!.toBits) +
        slack (value hi[i]!.toBits) (value m[i]!.toBits) (value x[i + 1]!.toBits - value x[i]!.toBits) := by
      linarith
    nlinarith

theorem slack_nonneg {v s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) : 0 ≤ slack v s d := by
  unfold slack; positivity

theorem cellSpread_nonneg {x lo hi m : Array Float} (hv : Valid x lo hi m) {i : ℕ}
    (hin : i < lo.size) : 0 ≤ cellSpread x lo hi m i := by
  obtain ⟨h1, -, -, hord, -, h6⟩ := hv.2.2.2.2.2 i hin
  have := mul_nonneg h6 (sub_nonneg.mpr h1)
  unfold cellSpread
  linarith

theorem widthBound_nonneg {x lo hi m : Array Float} (hv : Valid x lo hi m) {i : ℕ}
    (hin : i < lo.size) : 0 ≤ widthBound x lo hi m i := by
  obtain ⟨h1, -, -, -, -, h6⟩ := hv.2.2.2.2.2 i hin
  have hd := sub_nonneg.mpr h1
  have := cellSpread_nonneg hv hin
  have := slack_nonneg (v := val lo i) h6 hd
  have := slack_nonneg (v := val hi i) h6 hd
  unfold widthBound
  positivity

/-- The width of a cell's enclosure is accepted for input of moderate magnitude. -/
theorem width_accepts {x lo hi m : Array Float} (hv : Valid x lo hi m) (hmod : Moderate x lo hi m)
    {i : ℕ} (hin : i < lo.size) : (width (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!)).status = 0 := by
  obtain ⟨hpos, hxs, hhs, hms, fx, hc⟩ := hv
  obtain ⟨h1, h2, h3, hord, h5, h6⟩ := hc i hin
  obtain ⟨hmx, hmc⟩ := hmod
  obtain ⟨b1, b2, b3⟩ := hmc i hin
  have hp : (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!).status = 0 :=
    part_accepts (fx i hin.le) (fx (i + 1) hin) h2 h3 h5 (hmx i hin.le) (hmx (i + 1) hin)
      (by unfold val at h6 b1; rw [abs_of_nonneg h6]; exact b1) b2 b3
  obtain ⟨fL, fU, nL1, nL2, nU1, nU2⟩ := part_sound hp h6 h1
  have bx0 := hmx i hin.le
  have bx1 := hmx (i + 1) hin
  rw [abs_le] at bx0 bx1 b2 b3
  unfold val at *
  set d := value x[i + 1]!.toBits - value x[i]!.toBits
  have hd : 0 ≤ d := sub_nonneg.mpr h1
  have hd' : d ≤ 2 ^ 441 := by simp only [d]; linarith [bx0.1, bx1.2]
  have hMd : value m[i]!.toBits * d ≤ 2 ^ 881 := by
    calc value m[i]!.toBits * d ≤ 2 ^ 440 * 2 ^ 441 := mul_le_mul b1 hd' hd (by positivity)
      _ = 2 ^ 881 := by norm_num
  have hMd0 : 0 ≤ value m[i]!.toBits * d := mul_nonneg h6 hd
  have sl : ∀ v : ℝ, |v| ≤ 2 ^ 890 → slack v (value m[i]!.toBits) d ≤ 2 ^ 843 := by
    intro v hv'
    unfold slack
    have e1 : (|v| + value m[i]!.toBits * d) / 2 ^ 49 ≤ (2 ^ 890 + 2 ^ 881) / 2 ^ 49 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e2 : (value m[i]!.toBits + 1) / 2 ^ 1072 ≤ (2 ^ 440 + 1) / 2 ^ 1072 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e3 : ((2 : ℝ) ^ 890 + 2 ^ 881) / 2 ^ 49 + (2 ^ 440 + 1) / 2 ^ 1072 ≤ 2 ^ 843 := by
      norm_num
    linarith
  have sL := sl (value lo[i]!.toBits) (abs_le.mpr b2)
  have sU := sl (value hi[i]!.toBits) (abs_le.mpr b3)
  have hbound : |value (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!).hi.toBits -
      value (part x[i]! x[i + 1]! lo[i]! hi[i]! m[i]!).lo.toBits| ≤ 2 ^ 893 := by
    rw [abs_le]
    constructor
    · linarith [nU1, nL2, hord, hMd0]
    · linarith [nU2, nL1, b2.1, b3.2, hMd, sL, sU]
  exact width_ok hp (sub_accepts true fU fL (Library.Numerics.Interval.Cells.lt900 hbound
    (by norm_num)))

/-- The state of the loop of `spread` after `k` cells. -/
def Widest (x lo hi m : Array Float) (k : ℕ) (acc : Spread) : Prop :=
  (acc.status = 0 ∨ acc.status = 3) ∧
    (acc.status = 0 → Finite acc.value.toBits ∧ 0 ≤ value acc.value.toBits ∧
      (∀ j < k, (width (part x[j]! x[j + 1]! lo[j]! hi[j]! m[j]!)).status = 0 ∧
        value (width (part x[j]! x[j + 1]! lo[j]! hi[j]! m[j]!)).value.toBits ≤
          value acc.value.toBits) ∧
      (value acc.value.toBits = 0 ∨ ∃ j < k,
        value acc.value.toBits = value (width (part x[j]! x[j + 1]! lo[j]! hi[j]! m[j]!)).value.toBits)) ∧
    ((∀ j < k, (width (part x[j]! x[j + 1]! lo[j]! hi[j]! m[j]!)).status = 0) → acc.status = 0)

theorem widest_loop {x lo hi m : Array Float} (hv : Valid x lo hi m) (hlo : lo.size < 2 ^ 63)
    (hn : lo.size.toUInt64.toNat = lo.size) :
    Widest x lo hi m lo.size (LeanExe.loop lo.size.toUInt64 ⟨0, 0.0⟩
      fun i acc => widest acc (width (cell x lo hi m i))) := by
  have := loop_induction (n := lo.size.toUInt64) (init := (⟨0, 0.0⟩ : Spread))
    (f := fun i acc => widest acc (width (cell x lo hi m i))) (Widest x lo hi m)
    ⟨Or.inl rfl, fun _ => ⟨zero_lit_value.1, by rw [zero_lit_value.2], fun j hj => absurd hj
      (Nat.not_lt_zero _), Or.inl zero_lit_value.2⟩, fun _ => rfl⟩
    (fun k s hk hs => ?_)
  · rwa [hn] at this
  · rw [hn] at hk
    have hx : x.size = lo.size + 1 := hv.2.1
    rw [cell_eq (by omega)]
    obtain ⟨hs01, hs0, hsacc⟩ := hs
    refine ⟨widest_status _ _, fun h0 => ?_, fun hall => ?_⟩
    · obtain ⟨ss, sw, ev⟩ := widest_eq h0
      obtain ⟨fs, s0, sle, seq⟩ := hs0 ss
      obtain ⟨fw, -, -⟩ := width_cell hv hk sw
      obtain ⟨fm, vm⟩ := fmax_value fs fw
      rw [ev]
      refine ⟨fm, by rw [vm]; exact s0.trans (le_max_left _ _), fun j hj => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · obtain ⟨a, b⟩ := sle j hj
          exact ⟨a, by rw [vm]; exact b.trans (le_max_left _ _)⟩
        · exact ⟨sw, by rw [vm]; exact le_max_right _ _⟩
      · rw [vm]
        rcases le_total (value s.value.toBits)
            (value (width (part x[k]! x[k + 1]! lo[k]! hi[k]! m[k]!)).value.toBits) with hle | hle
        · rw [max_eq_right hle]; exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
        · rw [max_eq_left hle]
          rcases seq with h | ⟨j, hj, e⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, e⟩
    · exact widest_ok (hsacc fun j hj => hall j (Nat.lt_succ_of_lt hj))
        (hall k (Nat.lt_succ_self k))

/-- **The spread.**  `spread` meets `SpreadSpec`. -/
theorem spread_sound {x lo hi m : Array Float} (hx : x.size < 2 ^ 63)
    (hlo : lo.size < 2 ^ 63) (hhi : hi.size < 2 ^ 63) (hm : m.size < 2 ^ 63) :
    SpreadSpec x lo hi m (spread x lo hi m) := by
  have hn := size_word hlo
  have hvi := valid_iff hx hlo hhi hm
  by_cases hv : valid x lo hi m = true
  · have hV := hvi.mp hv
    have e : spread x lo hi m = LeanExe.loop lo.size.toUInt64 ⟨0, 0.0⟩
        fun i acc => widest acc (width (cell x lo hi m i)) := by
      unfold spread; rw [ite_eq_left hv]
    rw [e]
    obtain ⟨h03, hacc, hall⟩ := widest_loop hV hlo hn
    refine ⟨?_, ⟨fun h => ?_, fun h => absurd hV h⟩, fun h0 => ?_, fun _ hmod => ?_⟩
    · rcases h03 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases h03 with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
    · obtain ⟨fv, v0, vle, veq⟩ := hacc h0
      have hcell : ∀ i < lo.size, cellSpread x lo hi m i ≤ value
          (LeanExe.loop lo.size.toUInt64 ⟨0, 0.0⟩
            fun i acc => widest acc (width (cell x lo hi m i))).value.toBits := fun i hi' =>
        (width_cell hV hi' (vle i hi').1).2.1.trans (vle i hi').2
      refine ⟨hV, fv, hcell, fun f g hf hg t t0 t1 => ?_, ?_⟩
      · obtain ⟨hpos, -, -, -, -, hc⟩ := hV
        obtain ⟨i, hin, c1, c2⟩ := cover hpos (fun i hi' => (hc i hi').1) t0 t1
        have hs := fits_sep hf hg hin c1 c2
        have hM := (hc i hin).2.2.2.2.2
        have : val m i * (t - val x i) ≤ val m i * (val x (i + 1) - val x i) :=
          mul_le_mul_of_nonneg_left (by linarith) hM
        rw [abs_sub_comm]
        have := hcell i hin
        unfold cellSpread at this
        linarith
      · rcases veq with h | ⟨j, hj, ej⟩
        · exact ⟨0, hV.1, by rw [h]; exact widthBound_nonneg hV hV.1⟩
        · exact ⟨j, hj, by rw [ej]; exact (width_cell hV hj (vle j hj).1).2.2⟩
    · exact hall fun j hj => width_accepts hV hmod hj
  · have e : spread x lo hi m = ⟨1, 0.0⟩ := by unfold spread; rw [ite_eq_right hv]
    rw [e]
    have hnv : ¬Valid x lo hi m := fun h => hv (hvi.mpr h)
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => hnv, fun _ => rfl⟩, fun h => absurd h (by decide),
      fun h => absurd h hnv⟩

end Library.Numerics.Interval.Cells
