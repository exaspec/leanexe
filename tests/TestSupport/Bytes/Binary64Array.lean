module

public import Library.Bytes.Binary64Array

@[expose] public section

/-! Cases of `Library.Bytes.Binary64Array.check` on literal bytes, each decided by the kernel: an
agreement, a changed bit, an extra and a missing byte, an extra and a missing word, the byte order,
signed zeros, NaNs other than the canonical NaN, the order of the reports, and the canonical NaN,
whose bytes are the bytes of every NaN element (`canonicalNaN_encodes`).  Floating-point equality
identifies the zeros and rejects every NaN (`zeros_beq`, `nan_beq`), and the check does neither. -/

namespace TestSupport.Bytes.Binary64Array

open Library.Bytes.Binary64Array

/-- `1.0`, `-2.5`, `+0.0`, `-0.0`, `+∞`, `-∞`, the smallest subnormal, and the largest finite
value. -/
def values : Array Float :=
  #[1.0, -2.5, 0.0, -0.0, Float.ofBits 0x7FF0000000000000, Float.ofBits 0xFFF0000000000000,
    Float.ofBits 0x0000000000000001, Float.ofBits 0x7FEFFFFFFFFFFFFF]

/-- The bytes of `values`. -/
def valueBytes : ByteArray :=
  ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F,
     0, 0, 0, 0, 0, 0, 0x04, 0xC0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0x80,
     0, 0, 0, 0, 0, 0, 0xF0, 0x7F,
     0, 0, 0, 0, 0, 0, 0xF0, 0xFF,
     1, 0, 0, 0, 0, 0, 0, 0,
     0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xEF, 0x7F]⟩

theorem values_agree : check valueBytes values = .agree := by decide +kernel

theorem values_encodes : Encodes valueBytes values := by decide +kernel

theorem empty_encodes : Encodes ⟨#[]⟩ #[] := by decide +kernel

/-- Bit 0 of `1.0` changed. -/
theorem changed_bit :
    check ⟨#[1, 0, 0, 0, 0, 0, 0xF0, 0x3F]⟩ #[1.0] =
      .wordMismatch 0 0x3FF0000000000001 0x3FF0000000000000 := by decide +kernel

/-- Bit 63 of the last word of `valueBytes` changed, after seven words that agree. -/
theorem changed_sign_bit :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F,
             0, 0, 0, 0, 0, 0, 0x04, 0xC0,
             0, 0, 0, 0, 0, 0, 0, 0,
             0, 0, 0, 0, 0, 0, 0, 0x80,
             0, 0, 0, 0, 0, 0, 0xF0, 0x7F,
             0, 0, 0, 0, 0, 0, 0xF0, 0xFF,
             1, 0, 0, 0, 0, 0, 0, 0,
             0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xEF, 0xFF]⟩ values =
      .wordMismatch 7 0xFFEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF := by decide +kernel

theorem not_encodes_changed_bit : ¬ Encodes ⟨#[1, 0, 0, 0, 0, 0, 0xF0, 0x3F]⟩ #[1.0] := by
  decide +kernel

/-- Bit 0 of `+∞` changed, which gives a NaN that is the bits of no float. -/
theorem changed_bit_nan :
    check ⟨#[1, 0, 0, 0, 0, 0, 0xF0, 0x7F]⟩ #[Float.ofBits 0x7FF0000000000000] =
      .noncanonicalNaN 0 0x7FF0000000000001 := by decide +kernel

theorem extra_byte : check ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0]⟩ #[1.0] = .partialWord 9 := by
  decide +kernel

theorem missing_byte : check ⟨#[0, 0, 0, 0, 0, 0, 0xF0]⟩ #[1.0] = .partialWord 7 := by
  decide +kernel

theorem extra_word :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0xF0, 0x3F]⟩ #[1.0] =
      .countMismatch 2 1 := by decide +kernel

theorem missing_word :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F]⟩ #[1.0, 1.0] = .countMismatch 1 2 := by decide +kernel

theorem empty_bytes : check ⟨#[]⟩ #[1.0] = .countMismatch 0 1 := by decide +kernel

/-- The bytes of `1.0` with the most significant first. -/
theorem big_endian :
    check ⟨#[0x3F, 0xF0, 0, 0, 0, 0, 0, 0]⟩ #[1.0] =
      .wordMismatch 0 0x000000000000F03F 0x3FF0000000000000 := by decide +kernel

theorem negative_zero_bytes :
    check ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩ #[0.0] = .wordMismatch 0 0x8000000000000000 0 := by
  decide +kernel

theorem positive_zero_bytes :
    check ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩ #[-0.0] = .wordMismatch 0 0 0x8000000000000000 := by
  decide +kernel

/-- The bytes of `-0.0` are the bytes of an array of floats, but not of `#[0.0]`. -/
theorem negative_zero_differs :
    (∃ ys : Array Float, Encodes ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩ ys) ∧
      ¬ Encodes ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩ #[0.0] :=
  (differs_iff _ _).mp (by decide +kernel)

/-- Floating-point equality identifies the zeros. -/
theorem zeros_beq : ((0.0 : Float) == -0.0) = true := by decide +kernel

/-- A signaling NaN. -/
theorem signaling_nan :
    check ⟨#[1, 0, 0, 0, 0, 0, 0xF0, 0x7F]⟩ #[Float.ofBits 0x7FF0000000000001] =
      .noncanonicalNaN 0 0x7FF0000000000001 := by decide +kernel

/-- A quiet NaN with a payload. -/
theorem payload_nan :
    check ⟨#[1, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ #[Float.ofBits 0x7FF8000000000001] =
      .noncanonicalNaN 0 0x7FF8000000000001 := by decide +kernel

/-- The quiet NaN with the sign bit set. -/
theorem negative_nan :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0xFF]⟩ #[Float.ofBits 0xFFF8000000000000] =
      .noncanonicalNaN 0 0xFFF8000000000000 := by decide +kernel

/-- No array of floats has the bytes of the negative quiet NaN. -/
theorem negative_nan_malformed (ys : Array Float) :
    ¬ Encodes ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0xFF]⟩ ys :=
  (malformed_iff _ #[]).mp (by decide +kernel) ys

/-- A NaN other than the canonical NaN is reported before an earlier word that differs. -/
theorem nan_before_mismatch :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0xF8, 0xFF]⟩ #[2.0, 1.0] =
      .noncanonicalNaN 1 0xFFF8000000000000 := by decide +kernel

/-- A partial word is reported before a NaN other than the canonical NaN. -/
theorem partial_before_nan :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0xFF, 0]⟩ #[] = .partialWord 9 := by decide +kernel

/-- A different number of words is reported before a word that differs. -/
theorem count_before_mismatch :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F]⟩ #[2.0, 2.0] = .countMismatch 1 2 := by
  decide +kernel

/-- The canonical NaN agrees with every NaN element. -/
theorem canonical_nan :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ #[Float.nan] = .agree ∧
      check ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ #[0.0 / 0.0] = .agree ∧
      check ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ #[Float.ofBits 0xFFF8000000000000] = .agree ∧
      check ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ #[Float.ofBits 0x7FF0000000000001] = .agree := by
  decide +kernel

theorem canonical_nan_number :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ #[1.0] =
      .wordMismatch 0 0x7FF8000000000000 0x3FF0000000000000 := by decide +kernel

/-- A NaN element against the bytes of a number. -/
theorem nan_element_number :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F]⟩ #[Float.nan] =
      .wordMismatch 0 0x3FF0000000000000 0x7FF8000000000000 := by decide +kernel

/-- The canonical NaN after a word that agrees. -/
theorem canonical_nan_second :
    check ⟨#[0, 0, 0, 0, 0, 0, 0xF0, 0x3F, 0, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ #[1.0, 0.0 / 0.0] =
      .agree := by decide +kernel

/-- Floating-point equality rejects a NaN against itself. -/
theorem nan_beq : (Float.nan == Float.nan) = false := by decide +kernel

/-- The bytes of the canonical NaN are the bytes of `#[x]` exactly when `x` is a NaN. -/
theorem canonicalNaN_encodes (x : Float) :
    Encodes ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ #[x] ↔ Wasm.IEEE64.isNaN x.toBits = true := by
  constructor
  · intro h
    have hw := h.wordAt_eq (i := 0) (by simp)
    have h0 : wordAt ⟨#[0, 0, 0, 0, 0, 0, 0xF8, 0x7F]⟩ 0 = Wasm.IEEE64.canonicalNaN := by
      decide +kernel
    rw [h0] at hw
    simp only [List.getElem_toArray, List.getElem_cons_zero] at hw
    rw [← hw]
    decide
  · intro h
    have hc := LeanExe.ProofKit.F64Bits.toBits_canonical x
    rw [ite_eq_left h] at hc
    rw [encodes_iff]
    refine ⟨rfl, fun i hi k hk => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp only [List.getElem_toArray, List.getElem_cons_zero, ← hc]
    interval_cases k <;> decide

end TestSupport.Bytes.Binary64Array
