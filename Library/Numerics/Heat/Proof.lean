module

public import Library.Numerics.Heat.Cells
public import Library.Numerics.Heat.Bivariate
public import LeanExe.Dialect.ArrayLemmas

@[expose] public section

/-!
The soundness of `heatCheck`.  Each coefficient interval encloses the exact coefficient of the
residual or of `v - g` (`residualCoef_encloses`, `gapCoef_encloses`), so `boxI` encloses the
polynomial over a box (`boxI_encloses`).  The scans keep `Good` over the cells already visited,
and the cells cover the rectangle, its bottom, and its sides.  `valid_iff` states the input check
as `Valid`, and `heatCheck_sound` combines these with `heat_stability_uniform`.
-/

namespace Library.Numerics.Heat

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Bounds LeanExe.Dialect Set

set_option exponentiation.threshold 4096

/-! ### Coefficients -/

theorem index_toNat {m n i j : UInt64} (hm : m.toNat ≤ 2 ^ 16) (hn : n.toNat ≤ 2 ^ 16)
    (hi : i.toNat < m.toNat) (hj : j.toNat < n.toNat) :
    (i * n + j).toNat = i.toNat * n.toNat + j.toNat := by
  have h1 : i.toNat * n.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul (by omega) hn
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem coefPoint_encloses (m n : UInt64) (c : Array Float) (i j : UInt64)
    (hm : m.toNat ≤ 2 ^ 16) (hn : n.toNat ≤ 2 ^ 16) :
    Encloses (coefPoint m n c i j) (coefOf m.toNat n.toNat c i.toNat j.toNat) := by
  unfold coefPoint coefOf
  by_cases h : (decide (i < m) && decide (j < n)) = true
  · have h' : i.toNat < m.toNat ∧ j.toNat < n.toNat := by
      simpa [UInt64.lt_iff_toNat_lt] using h
    rw [ite_eq_left h, ite_eq_left h', index_toNat hm hn h'.1 h'.2]
    exact encloses_point _
  · have h' : ¬ (i.toNat < m.toNat ∧ j.toNat < n.toNat) := by
      simpa [UInt64.lt_iff_toNat_lt] using h
    rw [ite_eq_right h, ite_eq_right h']
    exact encloses_zero

theorem residualCoef_encloses (kappa : Float) (m n : UInt64) (v f : Array Float) (i j : UInt64)
    (hm : m.toNat ≤ 2 ^ 16) (hn : n.toNat ≤ 2 ^ 16) (hi : i.toNat < 2 ^ 16)
    (hj : j.toNat < 2 ^ 16) :
    Encloses (residualCoef kappa m n v f i j)
      (residualCoefs (value kappa.toBits) m.toNat n.toNat v f i.toNat j.toNat) := by
  have hj1 : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]; omega
  have hi2 : (i + 2).toNat = i.toNat + 2 := by
    rw [UInt64.toNat_add]; simp; omega
  have hp : ((i + 2) * (i + 1)).toNat = (i.toNat + 2) * (i.toNat + 1) := by
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]; omega
    have : (i.toNat + 2) * (i.toNat + 1) < 2 ^ 64 := by
      have := Nat.mul_le_mul (show i.toNat + 2 ≤ 2 ^ 17 by omega) (show i.toNat + 1 ≤ 2 ^ 17 by omega)
      omega
    rw [UInt64.toNat_mul, hi2, hi1, Nat.mod_eq_of_lt this]
  have e := encloses_sub (encloses_sub
    (encloses_mul (encloses_nat (k := j + 1) (by omega)) (coefPoint_encloses m n v i (j + 1) hm hn))
    (encloses_mul (encloses_point kappa) (encloses_mul
      (encloses_nat (k := (i + 2) * (i + 1)) (by
        rw [hp]
        have := Nat.mul_le_mul (show i.toNat + 2 ≤ 2 ^ 17 by omega)
          (show i.toNat + 1 ≤ 2 ^ 17 by omega)
        omega))
      (coefPoint_encloses m n v (i + 2) j hm hn))))
    (coefPoint_encloses m n f i j hm hn)
  unfold residualCoef
  convert e using 1
  unfold residualCoefs dT dX
  rw [hj1, hi2, hp]
  push_cast
  ring

theorem gapCoef_encloses (m n : UInt64) (v g : Array Float) (i j : UInt64)
    (hm : m.toNat ≤ 2 ^ 16) (hn : n.toNat ≤ 2 ^ 16) :
    Encloses (gapCoef m n v g i j) (gapCoefs m.toNat n.toNat v g i.toNat j.toNat) :=
  encloses_sub (coefPoint_encloses m n v i j hm hn) (coefPoint_encloses m n g i j hm hn)

/-- The exact coefficients of the residual for `res`, of `v - g` otherwise. -/
noncomputable def realCoefs (res : Bool) (κ : ℝ) (m n : ℕ) (v f g : Array Float) :
    ℕ → ℕ → ℝ :=
  if res then residualCoefs κ m n v f else gapCoefs m n v g

theorem coefI_encloses (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float)
    (i j : UInt64) (hm : m.toNat ≤ 2 ^ 16) (hn : n.toNat ≤ 2 ^ 16) (hi : i.toNat < 2 ^ 16)
    (hj : j.toNat < 2 ^ 16) :
    Encloses (coefI res kappa m n v f g i j)
      (realCoefs res (value kappa.toBits) m.toNat n.toNat v f g i.toNat j.toNat) := by
  unfold coefI realCoefs
  cases res
  · exact gapCoef_encloses m n v g i j hm hn
  · exact residualCoef_encloses kappa m n v f i j hm hn hi hj

/-! ### Boxes -/

theorem rowI_encloses (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float)
    (i : UInt64) {T : Interval} {t : ℝ} (hT : Encloses T t) (hm : m.toNat ≤ 2 ^ 16)
    (hn1 : 1 ≤ n.toNat) (hn : n.toNat ≤ 2 ^ 16) (hi : i.toNat < 2 ^ 16) :
    Encloses (rowI res kappa m n v f g i T)
      (∑ j ∈ Finset.range n.toNat,
        realCoefs res (value kappa.toBits) m.toNat n.toNat v f g i.toNat j * t ^ j) := by
  unfold rowI
  exact horner_loop_encloses hn1 (coefI res kappa m n v f g i)
    (fun j => realCoefs res (value kappa.toBits) m.toNat n.toNat v f g i.toNat j) hT
    fun j hj => coefI_encloses res kappa m n v f g i j hm hn hi (by omega)

theorem boxI_encloses (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float)
    {X T : Interval} {x t : ℝ} (hX : Encloses X x) (hT : Encloses T t) (hm1 : 1 ≤ m.toNat)
    (hm : m.toNat ≤ 2 ^ 16) (hn1 : 1 ≤ n.toNat) (hn : n.toNat ≤ 2 ^ 16) :
    Encloses (boxI res kappa m n v f g X T)
      (bsum (realCoefs res (value kappa.toBits) m.toNat n.toNat v f g) m.toNat n.toNat x t) := by
  unfold boxI
  have h := horner_loop_encloses hm1 (fun i => rowI res kappa m n v f g i T)
    (fun i => ∑ j ∈ Finset.range n.toNat,
      realCoefs res (value kappa.toBits) m.toNat n.toNat v f g i j * t ^ j) hX
    fun i hi => rowI_encloses res kappa m n v f g i hT hm hn1 hn (by omega)
  convert h using 1
  unfold bsum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem colI_encloses (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float)
    (j : UInt64) {X : Interval} {x : ℝ} (hX : Encloses X x) (hm1 : 1 ≤ m.toNat)
    (hm : m.toNat ≤ 2 ^ 16) (hn : n.toNat ≤ 2 ^ 16) (hj : j.toNat < 2 ^ 16) :
    Encloses (colI res kappa m n v f g j X)
      (∑ i ∈ Finset.range m.toNat,
        realCoefs res (value kappa.toBits) m.toNat n.toNat v f g i j.toNat * x ^ i) := by
  unfold colI
  exact horner_loop_encloses hm1 (fun i => coefI res kappa m n v f g i j)
    (fun i => realCoefs res (value kappa.toBits) m.toNat n.toNat v f g i j.toNat) hX
    fun i hi => coefI_encloses res kappa m n v f g i j hm hn (by omega) hj

theorem boxC_encloses (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float)
    {X T : Interval} {x t : ℝ} (hX : Encloses X x) (hT : Encloses T t) (hm1 : 1 ≤ m.toNat)
    (hm : m.toNat ≤ 2 ^ 16) (hn1 : 1 ≤ n.toNat) (hn : n.toNat ≤ 2 ^ 16) :
    Encloses (boxC res kappa m n v f g X T)
      (bsum (realCoefs res (value kappa.toBits) m.toNat n.toNat v f g) m.toNat n.toNat x t) := by
  unfold boxC
  have h := horner_loop_encloses hn1 (fun j => colI res kappa m n v f g j X)
    (fun j => ∑ i ∈ Finset.range m.toNat,
      realCoefs res (value kappa.toBits) m.toNat n.toNat v f g i j * x ^ i) hT
    fun j hj => colI_encloses res kappa m n v f g j hX hm1 hm hn (by omega)
  convert h using 1
  unfold bsum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

/-! ### Scans -/

/-- The word of a loop index below a count of words. -/
theorem ofNat_toNat {k : ℕ} {N : UInt64} (h : k < N.toNat) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (lt_trans h N.toNat_lt)

/-- The facts on the counts that the scans need. -/
structure Counts (m n nx nt : UInt64) : Prop where
  m1 : 1 ≤ m.toNat
  m2 : m.toNat ≤ 2 ^ 16
  n1 : 1 ≤ n.toNat
  n2 : n.toNat ≤ 2 ^ 16
  nx1 : 1 ≤ nx.toNat
  nx2 : nx.toNat ≤ 2 ^ 16
  nt1 : 1 ≤ nt.toNat
  nt2 : nt.toNat ≤ 2 ^ 16

theorem residualScan_good (kappa len horizon : Float) (m n nx nt : UInt64) (v f g : Array Float)
    (hc : Counts m n nx nt) (hL : 0 ≤ value len.toBits) (hT : 0 ≤ value horizon.toBits) :
    Good (fun y => ∃ a < nx.toNat, ∃ b < nt.toNat, ∃ x t,
        InCell (value len.toBits) nx.toNat a x ∧ InCell (value horizon.toBits) nt.toNat b t ∧
        y = bsum (residualCoefs (value kappa.toBits) m.toNat n.toNat v f) m.toNat n.toNat x t)
      (residualScan kappa len horizon m n nx nt v f g) := by
  set L := value len.toBits
  set T := value horizon.toBits
  set R := bsum (residualCoefs (value kappa.toBits) m.toNat n.toNat v f) m.toNat n.toNat
  unfold residualScan
  refine loop_induction (P := fun a s => Good (fun y => ∃ a' < a, ∃ b < nt.toNat, ∃ x t,
    InCell L nx.toNat a' x ∧ InCell T nt.toNat b t ∧ y = R x t) s) ?_ ?_
  · exact good_start.mono fun y ⟨a', ha', _⟩ => absurd ha' (Nat.not_lt_zero _)
  · intro a s ha hs
    dsimp only
    have hin := loop_induction (n := nt) (init := s)
      (f := fun b s' => absorb2 s' (boxI true kappa m n v f g (cellI len nx (UInt64.ofNat a))
        (cellI horizon nt b)) (boxC true kappa m n v f g (cellI len nx (UInt64.ofNat a))
        (cellI horizon nt b)))
      (fun b s' => Good (fun y => (∃ a' < a, ∃ b < nt.toNat, ∃ x t,
        InCell L nx.toNat a' x ∧ InCell T nt.toNat b t ∧ y = R x t) ∨
        ∃ b' < b, ∃ x t, InCell L nx.toNat a x ∧ InCell T nt.toNat b' t ∧ y = R x t) s')
      (hs.mono fun y hy => hy.elim id fun ⟨b', hb', _⟩ => absurd hb' (Nat.not_lt_zero _))
      (fun b s' hb hs' => by
        have hXc : ∀ x, InCell L nx.toNat a x → Encloses (cellI len nx (UInt64.ofNat a)) x :=
          fun x hx => encloses_cellI len hc.nx2 (by rw [ofNat_toNat ha]; exact ha)
            (by rw [ofNat_toNat ha]; exact hx)
        have hTc : ∀ t, InCell T nt.toNat b t → Encloses (cellI horizon nt (UInt64.ofNat b)) t :=
          fun t ht => encloses_cellI horizon hc.nt2 (by rw [ofNat_toNat hb]; exact hb)
            (by rw [ofNat_toNat hb]; exact ht)
        have h := good_absorb2
          (I := boxI true kappa m n v f g (cellI len nx (UInt64.ofNat a))
            (cellI horizon nt (UInt64.ofNat b)))
          (J := boxC true kappa m n v f g (cellI len nx (UInt64.ofNat a))
            (cellI horizon nt (UInt64.ofNat b)))
          (S' := fun y => ∃ x t, InCell L nx.toNat a x ∧ InCell T nt.toNat b t ∧ y = R x t) hs'
          (fun y ⟨x, t, hx, ht, hy⟩ => by
            rw [hy]
            exact boxI_encloses true kappa m n v f g (hXc x hx) (hTc t ht) hc.m1 hc.m2 hc.n1 hc.n2)
          (fun y ⟨x, t, hx, ht, hy⟩ => by
            rw [hy]
            exact boxC_encloses true kappa m n v f g (hXc x hx) (hTc t ht) hc.m1 hc.m2 hc.n1 hc.n2)
          (y₀ := R (gridPt L nx.toNat a) (gridPt T nt.toNat b))
          ⟨_, _, inCell_left hL (by have := hc.nx1; omega) a,
            inCell_left hT (by have := hc.nt1; omega) b, rfl⟩
        refine h.mono fun y hy => ?_
        rcases hy with hA | ⟨b', hb', x, t, hx, ht, hy⟩
        · exact Or.inl (Or.inl hA)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb'' | rfl
          · exact Or.inl (Or.inr ⟨b', hb'', x, t, hx, ht, hy⟩)
          · exact Or.inr ⟨x, t, hx, ht, hy⟩)
    refine hin.mono fun y ⟨a', ha', b, hb, x, t, hx, ht, hy⟩ => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with ha'' | rfl
    · exact Or.inl ⟨a', ha'', b, hb, x, t, hx, ht, hy⟩
    · exact Or.inr ⟨b, hb, x, t, hx, ht, hy⟩

theorem bottomScan_good (kappa len : Float) (m n nx nt : UInt64) (v f g : Array Float)
    (hc : Counts m n nx nt) (hL : 0 ≤ value len.toBits) :
    Good (fun y => ∃ a < nx.toNat, ∃ x, InCell (value len.toBits) nx.toNat a x ∧
        y = bsum (gapCoefs m.toNat n.toNat v g) m.toNat n.toNat x 0)
      (bottomScan kappa len m n nx v f g) := by
  set L := value len.toBits
  set D := bsum (gapCoefs m.toNat n.toNat v g) m.toNat n.toNat
  unfold bottomScan
  refine loop_induction (P := fun a s => Good (fun y => ∃ a' < a, ∃ x,
    InCell L nx.toNat a' x ∧ y = D x 0) s) ?_ ?_
  · exact good_start.mono fun y ⟨a', ha', _⟩ => absurd ha' (Nat.not_lt_zero _)
  · intro a s ha hs
    have h := good_absorb (I := boxI false kappa m n v f g (cellI len nx (UInt64.ofNat a))
        (point 0.0))
      (S' := fun y => ∃ x, InCell L nx.toNat a x ∧ y = D x 0) hs
      (fun y ⟨x, hx, hy⟩ => by
        rw [hy]
        exact boxI_encloses false kappa m n v f g
          (encloses_cellI len hc.nx2 (by rw [ofNat_toNat ha]; exact ha)
            (by rw [ofNat_toNat ha]; exact hx)) encloses_zero hc.m1 hc.m2 hc.n1 hc.n2)
      (y₀ := D (gridPt L nx.toNat a) 0)
      ⟨_, inCell_left hL (by have := hc.nx1; omega) a, rfl⟩
    refine h.mono fun y ⟨a', ha', x, hx, hy⟩ => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with ha'' | rfl
    · exact Or.inl ⟨a', ha'', x, hx, hy⟩
    · exact Or.inr ⟨x, hx, hy⟩

theorem sideScan_good (kappa len horizon : Float) (m n nx nt : UInt64) (v f g : Array Float)
    (hc : Counts m n nx nt) (hT : 0 ≤ value horizon.toBits) :
    Good (fun y => ∃ b < nt.toNat, ∃ t, InCell (value horizon.toBits) nt.toNat b t ∧
        (y = bsum (gapCoefs m.toNat n.toNat v g) m.toNat n.toNat 0 t ∨
          y = bsum (gapCoefs m.toNat n.toNat v g) m.toNat n.toNat (value len.toBits) t))
      (sideScan kappa len horizon m n nt v f g) := by
  set T := value horizon.toBits
  set D := bsum (gapCoefs m.toNat n.toNat v g) m.toNat n.toNat
  unfold sideScan
  refine loop_induction (P := fun b s => Good (fun y => ∃ b' < b, ∃ t,
    InCell T nt.toNat b' t ∧ (y = D 0 t ∨ y = D (value len.toBits) t)) s) ?_ ?_
  · exact good_start.mono fun y ⟨b', hb', _⟩ => absurd hb' (Nat.not_lt_zero _)
  · intro b s hb hs
    dsimp only
    have hcell : ∀ t, InCell T nt.toNat b t → Encloses (cellI horizon nt (UInt64.ofNat b)) t :=
      fun t ht => encloses_cellI horizon hc.nt2 (by rw [ofNat_toNat hb]; exact hb)
        (by rw [ofNat_toNat hb]; exact ht)
    have hw := inCell_left (N := nt.toNat) hT (by have := hc.nt1; omega) b
    have h1 := good_absorb (I := boxC false kappa m n v f g (point 0.0)
        (cellI horizon nt (UInt64.ofNat b)))
      (S' := fun y => ∃ t, InCell T nt.toNat b t ∧ y = D 0 t) hs
      (fun y ⟨t, ht, hy⟩ => by
        rw [hy]
        exact boxC_encloses false kappa m n v f g encloses_zero (hcell t ht) hc.m1 hc.m2 hc.n1
          hc.n2)
      (y₀ := D 0 (gridPt T nt.toNat b)) ⟨_, hw, rfl⟩
    have h2 := good_absorb (I := boxC false kappa m n v f g (point len)
        (cellI horizon nt (UInt64.ofNat b)))
      (S' := fun y => ∃ t, InCell T nt.toNat b t ∧ y = D (value len.toBits) t) h1
      (fun y ⟨t, ht, hy⟩ => by
        rw [hy]
        exact boxC_encloses false kappa m n v f g (encloses_point len) (hcell t ht) hc.m1 hc.m2
          hc.n1 hc.n2)
      (y₀ := D (value len.toBits) (gridPt T nt.toNat b)) ⟨_, hw, rfl⟩
    refine h2.mono fun y ⟨b', hb', t, ht, hy⟩ => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb'' | rfl
    · exact Or.inl (Or.inl ⟨b', hb'', t, ht, hy⟩)
    · rcases hy with hy | hy
      · exact Or.inl (Or.inr ⟨t, ht, hy⟩)
      · exact Or.inr ⟨t, ht, hy⟩

/-! ### The input check -/

theorem allFinite_iff (xs : Array Float) (h : xs.size < 2 ^ 64) :
    allFinite xs = true ↔ ∀ w ∈ xs, Finite w.toBits := by
  unfold allFinite
  rw [loop_and_iff, size_toUInt64 xs h]
  constructor
  · intro hk w hw
    obtain ⟨k, hk', rfl⟩ := Array.mem_iff_getElem.mp hw
    have := hk k hk'
    rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega), getElem!_pos xs k hk'] at this
    exact (finite_iff _).mp this
  · intro hw k hk
    rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega), getElem!_pos xs k hk]
    exact (finite_iff _).mpr (hw _ (Array.getElem_mem hk))

theorem pos_iff {x : Float} (hx : Finite x.toBits) : (0.0 < x) ↔ 0 < value x.toBits := by
  rw [lt_iff_value zero_lit_value.1 hx, zero_lit_value.2]

theorem size_iff (xs : Array Float) (m n : UInt64) (h : xs.size < 2 ^ 64)
    (hm : m.toNat ≤ 2 ^ 16) (hn : n.toNat ≤ 2 ^ 16) :
    (xs.size.toUInt64 == m * n) = true ↔ xs.size = m.toNat * n.toNat := by
  have hmn : m.toNat * n.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hm hn
  rw [beq_iff_eq, ← UInt64.toNat_inj, size_toUInt64 xs h, UInt64.toNat_mul,
    Nat.mod_eq_of_lt (by omega)]

theorem word_le_iff {a b : UInt64} : decide (a ≤ b) = true ↔ a.toNat ≤ b.toNat := by
  simp [UInt64.le_iff_toNat_le]

theorem one_toNat : (1 : UInt64).toNat = 1 := rfl

theorem limit_toNat : (65536 : UInt64).toNat = 2 ^ 16 := rfl

theorem valid_iff (kappa len horizon tol : Float) (m n nx nt : UInt64) (v f g : Array Float)
    (hv : v.size < 2 ^ 64) (hf : f.size < 2 ^ 64) (hg : g.size < 2 ^ 64) :
    valid kappa len horizon tol m n nx nt v f g = true ↔
      Valid kappa len horizon tol m n nx nt v f g := by
  unfold valid Valid
  simp only [Bool.and_eq_true, and_assoc]
  simp only [word_le_iff, one_toNat, limit_toNat]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩
    have f1 := (finite_iff _).mp h1
    have f2 := (finite_iff _).mp h2
    have f3 := (finite_iff _).mp h3
    exact ⟨f1, f2, f3, (finite_iff _).mp h4, (pos_iff f1).mp (of_decide_eq_true h5),
      (pos_iff f2).mp (of_decide_eq_true h6), (pos_iff f3).mp (of_decide_eq_true h7), h8, h9,
      h10, h11, h12, h13, h14, h15, (size_iff v m n hv h9 h11).mp h16,
      (size_iff f m n hf h9 h11).mp h17, (size_iff g m n hg h9 h11).mp h18,
      (allFinite_iff v hv).mp h19, (allFinite_iff f hf).mp h20, (allFinite_iff g hg).mp h21⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩
    exact ⟨(finite_iff _).mpr h1, (finite_iff _).mpr h2, (finite_iff _).mpr h3,
      (finite_iff _).mpr h4, decide_eq_true ((pos_iff h1).mpr h5),
      decide_eq_true ((pos_iff h2).mpr h6), decide_eq_true ((pos_iff h3).mpr h7), h8, h9, h10,
      h11, h12, h13, h14, h15, (size_iff v m n hv h9 h11).mpr h16,
      (size_iff f m n hf h9 h11).mpr h17, (size_iff g m n hg h9 h11).mpr h18,
      (allFinite_iff v hv).mpr h19, (allFinite_iff f hf).mpr h20, (allFinite_iff g hg).mpr h21⟩

/-! ### The checker -/

theorem eight_bits : (8.0 : Float).toBits = 0x4020000000000000 := by decide +kernel

theorem eight_value : Finite (8.0 : Float).toBits ∧ value (8.0 : Float).toBits = 8 := by
  have hs : Wasm.IEEE64.scaledValue 0x4020000000000000 = 2 ^ 1077 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [eight_bits]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [eight_bits, value, hs]; push_cast; norm_num

/-- **The checker's soundness.**  `heatCheck` meets `Certifies` on all arguments whose arrays have
fewer than `2^64` elements. -/
theorem heatCheck_sound (kappa len horizon tol : Float) (m n nx nt : UInt64)
    (v f g : Array Float) (hv : v.size < 2 ^ 64) (hf : f.size < 2 ^ 64) (hg : g.size < 2 ^ 64) :
    Certifies kappa len horizon tol m n nx nt v f g
      (heatCheck kappa len horizon tol m n nx nt v f g) := by
  have hiff := valid_iff kappa len horizon tol m n nx nt v f g hv hf hg
  unfold Certifies heatCheck
  by_cases hval : valid kappa len horizon tol m n nx nt v f g = true
  · have hV := hiff.mp hval
    obtain ⟨fκ, fL, fT, ftol, pκ, pL, pT, m1, m2, n1, n2, nx1, nx2, nt1, nt2, -, -, -, -, -, -⟩ :=
      hV
    have hc : Counts m n nx nt := ⟨m1, m2, n1, n2, nx1, nx2, nt1, nt2⟩
    rw [ite_eq_left hval]
    dsimp only
    have gr := residualScan_good kappa len horizon m n nx nt v f g hc pL.le pT.le
    have gb := bottomScan_good kappa len m n nx nt v f g hc pL.le
    have gs := sideScan_good kappa len horizon m n nx nt v f g hc pT.le
    generalize residualScan kappa len horizon m n nx nt v f g = r at gr ⊢
    generalize bottomScan kappa len m n nx v f g = b at gb ⊢
    generalize sideScan kappa len horizon m n nt v f g = s at gs ⊢
    have eq := encloses_div (encloses_mul (encloses_point len) (encloses_point len))
      (encloses_mul (encloses_point 8.0) (encloses_point kappa))
    rw [eight_value.2] at eq
    generalize div (mul (point len) (point len)) (mul (point 8.0) (point kappa)) = q at eq ⊢
    have hcv : min (value horizon.toBits) (value len.toBits ^ 2 / (8 * value kappa.toBits)) ≤
        value (if q.status == 0 then fmin horizon q.hi else horizon).toBits := by
      by_cases hq : q.status = 0
      · rw [ite_eq_left (by simpa using hq)]
        obtain ⟨-, -, qhf, -, qhi⟩ := eq hq
        rw [(fmin_value fT qhf).2, pow_two]
        exact min_le_min le_rfl qhi
      · rw [ite_eq_right (by simpa using hq)]
        exact min_le_left _ _
    generalize (if q.status == 0 then fmin horizon q.hi else horizon) = c at hcv ⊢
    have eB := encloses_add (encloses_point (fmax b.2 s.2))
      (encloses_mul (encloses_point r.2) (encloses_point c))
    generalize add (point (fmax b.2 s.2)) (mul (point r.2) (point c)) = B at eB ⊢
    by_cases hok : (r.1 && b.1 && s.1 && B.status == 0) = true
    · rw [ite_eq_left hok]
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨r1, b1⟩, s1⟩, Bs⟩ := hok
      obtain ⟨rf, r0, rb⟩ := gr r1
      obtain ⟨bf, -, bb⟩ := gb b1
      obtain ⟨sf, -, sb⟩ := gs s1
      set κ := value kappa.toBits
      set L := value len.toBits
      set T := value horizon.toBits
      obtain ⟨-, dv⟩ := fmax_value bf sf
      obtain ⟨-, -, Bhf, -, Bhi⟩ := eB Bs
      rw [dv] at Bhi
      have hmain : max (value b.2.toBits) (value s.2.toBits) +
          value r.2.toBits * min T (L ^ 2 / (8 * κ)) ≤ value B.hi.toBits := by
        have := mul_le_mul_of_nonneg_left hcv r0
        linarith
      have hres : ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T,
          |residual κ m.toNat n.toNat v f x t| ≤ value r.2.toBits := by
        intro x hx t ht
        obtain ⟨a, ha, hxa⟩ := exists_cell (N := nx.toNat) (by omega) hx.1 hx.2
        obtain ⟨c, hc', htc⟩ := exists_cell (N := nt.toNat) (by omega) ht.1 ht.2
        rw [residual_eq]
        exact rb _ ⟨a, ha, c, hc', x, t, hxa, htc, rfl⟩
      have hinit : ∀ x ∈ Icc 0 L,
          |bpoly m.toNat n.toNat v x 0 - bpoly m.toNat n.toNat g x 0| ≤ value b.2.toBits := by
        intro x hx
        obtain ⟨a, ha, hxa⟩ := exists_cell (N := nx.toNat) (by omega) hx.1 hx.2
        rw [gap_eq]
        exact bb _ ⟨a, ha, x, hxa, rfl⟩
      have hside : ∀ t ∈ Icc 0 T,
          |bpoly m.toNat n.toNat v 0 t - bpoly m.toNat n.toNat g 0 t| ≤ value s.2.toBits ∧
            |bpoly m.toNat n.toNat v L t - bpoly m.toNat n.toNat g L t| ≤ value s.2.toBits := by
        intro t ht
        obtain ⟨c, hc', htc⟩ := exists_cell (N := nt.toNat) (by omega) ht.1 ht.2
        rw [gap_eq, gap_eq]
        exact ⟨sb _ ⟨c, hc', t, htc, Or.inl rfl⟩, sb _ ⟨c, hc', t, htc, Or.inr rfl⟩⟩
      have hsol : ∀ u, IsHeatSolution κ L T (bpoly m.toNat n.toNat f) (bpoly m.toNat n.toNat g) u →
          ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, |bpoly m.toNat n.toNat v x t - u x t| ≤
            value B.hi.toBits := by
        intro u hu x hx t ht
        refine le_trans (heat_stability_uniform pκ pL pT hu (regular_bpoly m.toNat n.toNat v L T)
          (fun y hy s hs => by
            rw [residual_of_regular]
            exact hres y (Ioo_subset_Icc_self hy) s (Ioo_subset_Icc_self hs))
          hinit hside x hx t ht) hmain
      have hbounds : Bounds κ L T m.toNat n.toNat v f g (value r.2.toBits) (value b.2.toBits)
          (value s.2.toBits) (value B.hi.toBits) := ⟨hres, hinit, hside, hmain, hsol⟩
      by_cases htol : B.hi ≤ tol
      · rw [ite_eq_left htol]
        exact ⟨Or.inl rfl, ⟨fun h => by simp at h, fun h => absurd (hiff.mp hval) h⟩,
          fun _ => ⟨rf, bf, sf, Bhf, hbounds⟩, fun _ => (le_iff_value Bhf ftol).mp htol,
          fun h => by simp at h⟩
      · rw [ite_eq_right htol]
        exact ⟨Or.inr (Or.inr (Or.inl rfl)),
          ⟨fun h => by simp at h, fun h => absurd (hiff.mp hval) h⟩,
          fun _ => ⟨rf, bf, sf, Bhf, hbounds⟩, fun h => by simp at h,
          fun _ => lt_of_not_ge fun h => htol ((le_iff_value Bhf ftol).mpr h)⟩
    · rw [ite_eq_right hok]
      exact ⟨Or.inr (Or.inr (Or.inr rfl)),
        ⟨fun h => by simp at h, fun h => absurd (hiff.mp hval) h⟩,
        fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
  · rw [ite_eq_right hval]
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ h => hval (hiff.mpr h), fun _ => rfl⟩,
      fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩

end Library.Numerics.Heat
