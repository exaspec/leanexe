module

public import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Spec
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
The functional theorems of the host functions: `unpack32` builds `c` elements, element `j` the
binary32 value of `packedBits xs j`, and `check32` accepts exactly the shapes, byte counts, and
lengths of `ShapeFits`, for arrays of fewer than `2^64` words, whose sizes the word
`xs.size.toUInt64` holds.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32Host

theorem unpack32_size (xs : Array UInt64) (c : UInt64) : (unpack32 xs c).size = c.toNat :=
  LeanExe.Dialect.build_size _ _

theorem unpack32_get (xs : Array UInt64) (c : UInt64) {j : ℕ} (hj : j < c.toNat) :
    (unpack32 xs c)[j]! = Float32.ofBits (UInt32.ofNat (packedBits xs j)) := by
  have hj64 : j < 2 ^ 64 := lt_of_lt_of_le hj (Nat.le_of_lt c.toNat_lt)
  have hJ : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' hj64
  have hhalf : (UInt64.ofNat j / 2).toNat = j / 2 := by
    rw [UInt64.toNat_div, hJ]; rfl
  rw [unpack32, LeanExe.Dialect.build_get hj]
  simp only [beq_iff_eq]
  by_cases he : j % 2 = 0
  · have hw : UInt64.ofNat j % 2 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, hJ]; simpa using he
    simp only [hw, ↓reduceIte, hhalf]
    congr 1
    apply UInt32.toNat_inj.mp
    simp only [packedBits, he, Nat.mul_zero, pow_zero, Nat.div_one, UInt64.toNat_toUInt32,
      UInt32.toNat_ofNat']
    omega
  · have hw : ¬ UInt64.ofNat j % 2 = 0 := by
      intro h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_mod, hJ] at this
      exact he (by simpa using this)
    have ho : j % 2 = 1 := by omega
    simp only [hw, ↓reduceIte, hhalf]
    congr 1
    apply UInt32.toNat_inj.mp
    simp only [packedBits, ho, Nat.mul_one, UInt64.toNat_toUInt32, UInt32.toNat_ofNat',
      UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    norm_num

theorem bytes_eq (c x : UInt64) (hc : c.toNat < 2 ^ 29) :
    x = 4 * c ↔ x.toNat = 4 * c.toNat := by
  rw [← UInt64.toNat_inj, UInt64.toNat_mul, Nat.mod_eq_of_lt (by simp; omega)]
  rfl

theorem words_eq (xs : Array UInt64) (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    xs.size.toUInt64 = (x + 7) / 8 ↔ xs.size % 2 ^ 64 = (x.toNat + 7) / 8 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_add]
  simp only [Nat.toUInt64, UInt64.toNat_ofNat', UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat + 7 < 2 ^ 64)]

theorem dims_toNat {m n s : UInt64} (hm : m.toNat < 2 ^ 29) (hn : n.toNat < 2 ^ 32)
    (hs : s.toNat < 2 ^ 32) :
    (m * n).toNat = m.toNat * n.toNat ∧ (s * n).toNat = s.toNat * n.toNat ∧
      (m * s).toNat = m.toNat * s.toNat := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [UInt64.toNat_mul] <;> apply Nat.mod_eq_of_lt
  · calc m.toNat * n.toNat < 2 ^ 29 * 2 ^ 32 := Nat.mul_lt_mul'' hm hn
      _ ≤ 2 ^ 64 := by norm_num
  · calc s.toNat * n.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hs hn
      _ = 2 ^ 64 := by norm_num
  · calc m.toNat * s.toNat < 2 ^ 29 * 2 ^ 32 := Nat.mul_lt_mul'' hm hs
      _ ≤ 2 ^ 64 := by norm_num

/-- The words of an accepted check: the bounds and the byte counts over the naturals, and each
packed array's size modulo `2^64`. -/
theorem check32_sound {W b lo hi : Array UInt64} {wB bB loB hiB m n s : UInt64}
    (h : check32 W wB b bB lo loB hi hiB m n s = true) :
    m.toNat < 2 ^ 29 ∧ n.toNat < 2 ^ 32 ∧ s.toNat < 2 ^ 32 ∧ m.toNat * n.toNat < 2 ^ 29 ∧
      s.toNat * n.toNat < 2 ^ 29 ∧ m.toNat * s.toNat < 2 ^ 29 ∧
      wB.toNat = 4 * (m.toNat * n.toNat) ∧ bB.toNat = 4 * m.toNat ∧
      loB.toNat = 4 * (s.toNat * n.toNat) ∧ hiB.toNat = 4 * (s.toNat * n.toNat) ∧
      W.size % 2 ^ 64 = (wB.toNat + 7) / 8 ∧ b.size % 2 ^ 64 = (bB.toNat + 7) / 8 ∧
      lo.size % 2 ^ 64 = (loB.toNat + 7) / 8 ∧ hi.size % 2 ^ 64 = (hiB.toNat + 7) / 8 := by
  simp only [check32, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hn⟩, hs⟩, hmn⟩, hsn⟩, hms⟩, hwB⟩, hbB⟩, hloB⟩, hhiB⟩, hW⟩, hb⟩, hlo⟩,
    hhi⟩ := h
  have hm' : m.toNat < 2 ^ 29 := by simpa [UInt64.lt_iff_toNat_lt] using hm
  have hn' : n.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hn
  have hs' : s.toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hs
  obtain ⟨pmn, psn, pms⟩ := dims_toNat hm' hn' hs'
  have hmn' : m.toNat * n.toNat < 2 ^ 29 := by
    rw [← pmn]; simpa [UInt64.lt_iff_toNat_lt] using hmn
  have hsn' : s.toNat * n.toNat < 2 ^ 29 := by
    rw [← psn]; simpa [UInt64.lt_iff_toNat_lt] using hsn
  have hms' : m.toNat * s.toNat < 2 ^ 29 := by
    rw [← pms]; simpa [UInt64.lt_iff_toNat_lt] using hms
  have ewB := (bytes_eq _ wB (by rw [pmn]; exact hmn')).mp hwB
  have ebB := (bytes_eq _ bB hm').mp hbB
  have eloB := (bytes_eq _ loB (by rw [psn]; exact hsn')).mp hloB
  have ehiB := (bytes_eq _ hiB (by rw [psn]; exact hsn')).mp hhiB
  rw [pmn] at ewB
  rw [psn] at eloB ehiB
  refine ⟨hm', hn', hs', hmn', hsn', hms', ewB, ebB, eloB, ehiB, ?_, ?_, ?_, ?_⟩
  · exact (words_eq W wB (by omega)).mp hW
  · exact (words_eq b bB (by omega)).mp hb
  · exact (words_eq lo loB (by omega)).mp hlo
  · exact (words_eq hi hiB (by omega)).mp hhi

/-- For packed arrays of fewer than `2^64` words, `check32` accepts exactly the shapes, byte
counts, and lengths of `ShapeFits`. -/
theorem check32_iff {W b lo hi : Array UInt64} (wB bB loB hiB m n s : UInt64)
    (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64) (hlo : lo.size < 2 ^ 64)
    (hhi : hi.size < 2 ^ 64) :
    check32 W wB b bB lo loB hi hiB m n s = true ↔
      ShapeFits W wB.toNat b bB.toNat lo loB.toNat hi hiB.toNat m.toNat n.toNat s.toNat := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := check32_sound h
    rw [Nat.mod_eq_of_lt hW] at h11
    rw [Nat.mod_eq_of_lt hb] at h12
    rw [Nat.mod_eq_of_lt hlo] at h13
    rw [Nat.mod_eq_of_lt hhi] at h14
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    obtain ⟨pmn, psn, pms⟩ := dims_toNat h1 h2 h3
    simp only [check32, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
      UInt64.reduceToNat, pmn, psn, pms]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (bytes_eq _ wB (by rw [pmn]; exact h4)).mpr (by rw [pmn]; exact h7)
    · exact (bytes_eq _ bB h1).mpr h8
    · exact (bytes_eq _ loB (by rw [psn]; exact h5)).mpr (by rw [psn]; exact h9)
    · exact (bytes_eq _ hiB (by rw [psn]; exact h5)).mpr (by rw [psn]; exact h10)
    · exact (words_eq W wB (by omega)).mpr (by rw [Nat.mod_eq_of_lt hW]; exact h11)
    · exact (words_eq b bB (by omega)).mpr (by rw [Nat.mod_eq_of_lt hb]; exact h12)
    · exact (words_eq lo loB (by omega)).mpr (by rw [Nat.mod_eq_of_lt hlo]; exact h13)
    · exact (words_eq hi hiB (by omega)).mpr (by rw [Nat.mod_eq_of_lt hhi]; exact h14)

end Library.Numerics.LinearAlgebra.Interval.Channel32Host
