module

public import Library.Numerics.Filters.Kalman.Uart

@[expose] public section
namespace Library.Numerics.Filters.Kalman
open LeanExe.Native

/-- A byte and a phase in the request state. -/
def packByte (x phase : UInt64) : UInt64 := (x <<< 8) + phase

private theorem low8 (x : UInt64) : (x &&& 255).toNat = x.toNat % 256 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

private theorem unpack (x phase : UInt64) (hx : x.toNat < 256) (hp : phase.toNat < 256) :
    (packByte x phase &&& 255) = phase ∧
    ((packByte x phase >>> 8) &&& 255) = x := by
  have h : (packByte x phase).toNat = x.toNat * 256 + phase.toNat := by
    simp [packByte, UInt64.toNat_add, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
    <;> omega
  constructor
  · apply UInt64.toNat_inj.mp
    rw [low8, h]
    omega
  · apply UInt64.toNat_inj.mp
    rw [low8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h]
    simp
    <;> omega

theorem update_byte (x v : UInt64) (hx : x.toNat < 256) :
    (tick x (v &&& 255)).toNat < 256 := by
  have a := (tick_error x (v &&& 255)).1
  rw [low8] at a
  omega

/-- One complete transaction. The receive and transmit flags may vary
on each poll. While either is busy the same status request repeats. -/
theorem transaction (rx tx status rxFull txMask txRoom x v a b : UInt64)
    (hx : x.toNat < 256) :
    let f := poll rx tx status rxFull txMask txRoom
    let y := tick x (v &&& 255)
    f (packByte x 3) a = (packByte x 0, readReq status) ∧
    f (packByte x 0) a =
      (if a &&& rxFull != 0 then (packByte x 1, readReq rx)
       else (packByte x 0, readReq status)) ∧
    f (packByte x 1) v = (packByte y 2, readReq status) ∧
    f (packByte y 2) b =
      (if b &&& txMask == txRoom then (packByte y 3, writeReq tx y)
       else (packByte y 2, readReq status)) ∧ y.toNat < 256 := by
  let y := tick x (v &&& 255)
  have hy := update_byte x v hx
  obtain ⟨a0, b0⟩ := unpack x 0 hx (by decide)
  obtain ⟨a1, b1⟩ := unpack x 1 hx (by decide)
  obtain ⟨a2, b2⟩ := unpack y 2 hy (by decide)
  obtain ⟨a3, b3⟩ := unpack x 3 hx (by decide)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, hy⟩
  · simp [poll, a3, b3]
    <;> simp [packByte]
  · simp only [poll, a0, b0, beq_self_eq_true, ite_true]
    simp [packByte]
  · simp [poll, a1, b1, packByte] at *
    <;> simp_all
  · change poll _ _ _ _ _ _ (packByte y 2) b = _
    simp [poll, a2, b2]
    <;> rfl

#print axioms transaction
end Library.Numerics.Filters.Kalman
