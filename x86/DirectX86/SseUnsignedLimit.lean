module

public import DirectX86.SseOffset

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def maxWord : UInt64 := 0xffffffffffffffff

def unsignedLimit (v : Int) : UInt64 :=
  if v ≤ 0 then 0
  else if 2^64-1 ≤ v then maxWord else Wasm.IEEE32.intToUInt64 v

def unsignedSource (x : Value w) : UInt64 :=
  if nan x then 0
  else match truncInt x with
    | none => if negative x then 0 else maxWord
    | some v => unsignedLimit v

theorem source32 (x : UInt32) :
    unsignedSource (w := false) x.toBitVec = Wasm.i64TruncSatF32U x := rfl

set_option exponentiation.threshold 1074 in
theorem source64 (x : UInt64) :
    unsignedSource (w := true) x.toBitVec = Wasm.i64TruncSatF64U x := rfl

theorem unsigned_nat (n : Nat) (bound : n < 2^64) :
    unsignedLimit n = UInt64.ofNat n := by
  unfold unsignedLimit Wasm.IEEE32.intToUInt64
  split
  · have : n = 0 := by omega
    subst n; rfl
  split
  · have : n = 2^64-1 := by omega
    subst n; rfl
  rw [ite_eq_right (by omega)]
  rfl

theorem nonpositive (bad : nan x = true ∨ scaled x ≤ 0) :
    unsignedSource x = 0 := by
  unfold unsignedSource
  cases hn : nan x
  · simp only [hn,Bool.false_eq_true,↓reduceIte] at bad ⊢
    cases hi : infinite x
    · rw [trunc_finite hn hi]
      have h : signed (negative x) (whole x) ≤ 0 := by
        unfold scaled at bad
        cases e : negative x
        · simp [e,signed] at bad
          simp [whole,bad,signed]
        · simp [signed]
      exact ite_eq_left h
    · rw [trunc_inf hi]
      rw [scaled,infinity_magnitude hi] at bad
      have := ceiling_pos w
      cases e : negative x <;> simp [signed,e] at bad ⊢
      omega
  · rfl

theorem scaled_positive (pos : 0 < scaled x) :
    negative x = false ∧ scaled x = magnitude x := by
  unfold scaled signed at *
  cases h : negative x <;> simp_all
  omega

theorem unsigned_max (hn : nan x = false) (large : (threshold w 64 : Int) ≤ scaled x) :
    unsignedSource x = maxWord := by
  have pos : 0 < threshold w 64 := Nat.mul_pos (Nat.two_pow_pos _) (positive _)
  obtain ⟨s,v⟩ := scaled_positive (x := x) (by omega)
  unfold unsignedSource
  rw [ite_eq_right (Bool.eq_false_iff.mp hn)]
  cases hi : infinite x
  · rw [trunc_finite hn hi,s]
    have h : 2^64 ≤ whole x :=
      (Nat.le_div_iff_mul_le (positive w)).mpr (show threshold w 64 ≤ magnitude x by omega)
    change unsignedLimit (whole x) = _
    rw [unsignedLimit,ite_eq_right (by omega),ite_eq_left (by omega)]
  · rw [trunc_inf hi,s]; rfl

theorem unsigned_range (hn : nan x = false) (pos : 0 < scaled x)
    (lt : scaled x < (threshold w 64 : Int)) :
    decode w x = .finite false (magnitude x) ∧ scaled x = magnitude x ∧
    unsignedSource x = UInt64.ofNat (whole x) := by
  obtain ⟨s,v⟩ := scaled_positive pos
  have below : magnitude x < threshold w 64 := by omega
  have hi : infinite x = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [infinity_magnitude h] at below
    exact (limit64 w).2.asymm below
  refine ⟨by rw [finite_value hn hi,s],v,?_⟩
  rw [unsignedSource,ite_eq_right (Bool.eq_false_iff.mp hn),trunc_finite hn hi,s]
  exact unsigned_nat _ ((Nat.div_lt_iff_lt_mul (positive w)).mpr below)

#print axioms source64
#print axioms nonpositive
#print axioms unsigned_range
#print axioms unsigned_max

end LeanExe.X86.Execution.SSE
