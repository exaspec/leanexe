module

public import Interpreter.Wasm.IEEE32
public import Interpreter.Wasm.IEEE64

@[expose] public section

/-!
Output normalization for an observed float word. Multiplication by two in the
word's own width discards its sign. Only NaNs then exceed twice positive infinity.
The caller must know that the result represents a float, even for an integer ABI.
-/

namespace LeanExe.ProofKit.NaNWords

def normalize32 (w : UInt32) : UInt32 :=
  if 0xff000000 < w * 2 then 0x7fc00000 else w

def normalize64 (w : UInt64) : UInt64 :=
  if 0xffe0000000000000 < w * 2 then 0x7ff8000000000000 else w

theorem test32 (w : UInt32) : 0xff000000 < w * 2 ↔ Wasm.IEEE32.isNaN w := by
  simp only [Bool.and_eq_true, UInt32.lt_iff_toNat_lt, UInt32.toNat_mul, UInt32.reduceToNat,
    Wasm.IEEE32.isNaN, Wasm.IEEE32.exponent, Wasm.IEEE32.fraction, beq_iff_eq, bne_iff_ne]
  have := w.toNat_lt
  omega

theorem test64 (w : UInt64) : 0xffe0000000000000 < w * 2 ↔ Wasm.IEEE64.isNaN w := by
  simp only [Bool.and_eq_true, UInt64.lt_iff_toNat_lt, UInt64.toNat_mul, UInt64.reduceToNat,
    Wasm.IEEE64.isNaN, Wasm.IEEE64.exponent, Wasm.IEEE64.fraction, beq_iff_eq, bne_iff_ne]
  have := w.toNat_lt
  omega

/-- The engine either agrees bit for bit or chooses any encoding of a NaN result. -/
theorem normalize32_eq (actual expected : UInt32)
    (h : actual = expected ∨ (Wasm.IEEE32.isNaN actual ∧ expected = Wasm.IEEE32.canonicalNaN))
    (hc : Wasm.IEEE32.isNaN expected → expected = Wasm.IEEE32.canonicalNaN) :
    normalize32 actual = expected := by
  simp only [normalize32, test32]
  rcases h with rfl | ⟨ha, rfl⟩
  · split
    · exact (hc ‹_›).symm
    · rfl
  · simp only [ha, ↓reduceIte]; rfl

theorem normalize64_eq (actual expected : UInt64)
    (h : actual = expected ∨ (Wasm.IEEE64.isNaN actual ∧ expected = Wasm.IEEE64.canonicalNaN))
    (hc : Wasm.IEEE64.isNaN expected → expected = Wasm.IEEE64.canonicalNaN) :
    normalize64 actual = expected := by
  simp only [normalize64, test64]
  rcases h with rfl | ⟨ha, rfl⟩
  · split
    · exact (hc ‹_›).symm
    · rfl
  · simp only [ha, ↓reduceIte]; rfl

#print axioms normalize32_eq
#print axioms normalize64_eq

end LeanExe.ProofKit.NaNWords
