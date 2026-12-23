module

public import DirectX86.SseFields

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def infinityCode (w : Bool) := top w * radix w
def signCode (w s : Bool) : Nat := if s then 2 ^ (width w - 1) else 0
def encode (w s : Bool) (n : Nat) : Value w := BitVec.ofNat (width w) (signCode w s + n)
def packed (w s : Bool) (n : Nat) : Bits 64 := (encode w s n).zext 64

theorem set (x : Bits n) (k i : Nat) (b : Bool) (hi : i < n) :
    (x.setBit k b).getLsbD i = if i = k then b else x.getLsbD i := by
  rcases Nat.lt_trichotomy i k with lt | rfl | lt
  · simp [Bits.setBit,Bits.splice,Bits.slice,Bits.zext,lt.ne,lt]
  · cases b <;> simp [Bits.setBit,Bits.splice,Bits.slice,Bits.zext,hi,Bits.ofBool]
  · have big : ¬i-k < 1 := by omega
    simp [Bits.setBit,Bits.splice,Bits.slice,Bits.zext,lt.ne',big,show (Bits.ofBool 1 b).getLsbD (i-k) = false from
      BitVec.getLsbD_of_ge _ _ (by omega)]

theorem signBit (x : Bits (n+1)) (b : Bool) :
    x.setBit n b = BitVec.cons b (x.setWidth n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [set _ _ _ _ h,BitVec.getLsbD_cons]
  by_cases eq : i = n
  · simp [eq]
  · simp [eq,show i < n by omega]

theorem signBit_nat (x : Bits (n+1)) (b : Bool) :
    (x.setBit n b).toNat = (if b then 2 ^ n else 0) + x.toNat % 2^n := by
  rw [signBit,Bits.toNat,BitVec.toNat_cons',BitVec.toNat_setWidth]
  cases b <;> simp [Nat.shiftLeft_eq]

theorem maxCode (w : Bool) : infinityCode w < 2 ^ (width w - 1) := by
  cases w <;> decide

theorem encode_nat (w s : Bool) (n : Nat) (bound : n < 2 ^ (width w - 1)) :
    (encode w s n).toNat = signCode w s + n := by
  apply Nat.mod_eq_of_lt
  cases w <;> cases s <;>
    simp [signCode,width,format,FloatFormat.width,Ieee.double,Ieee.single] at * <;> omega

theorem pack_nat (w s : Bool) (n : Nat) (bound : n < 2 ^ (width w - 1)) :
    (Ieee.pack (format w) s n).toNat = signCode w s + n := by
  have lo : n < 2 ^ width w := Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have eq (k : Nat) (b : Bool) (h : n < 2^k) (h' : n < 2^(k+1)) :
      ((Bits.ofNat (k+1) n).setBit k b).toNat = (if b then 2^k else 0) + n := by
    rw [signBit_nat]
    change _ + n % 2^(k+1) % 2^k = _
    rw [Nat.mod_eq_of_lt h',Nat.mod_eq_of_lt h]
  cases w
  · exact eq 31 s bound lo
  · exact eq 63 s bound lo

theorem pack_eq (w s : Bool) (hn : n < 2 ^ (width w - 1)) :
    Ieee.pack (format w) s n = encode w s n := by
  apply BitVec.eq_of_toNat_eq
  exact (pack_nat w s n hn).trans (encode_nat w s n hn).symm

theorem pack_clean (w s : Bool) (hn : n ≤ infinityCode w) :
    nan (Ieee.pack (format w) s n : Value w) = false := by
  have hh := Nat.lt_of_le_of_lt hn (maxCode w)
  unfold nan exponent fraction
  rw [pack_nat _ _ _ hh]
  cases w <;> cases s <;>
    simp [signCode,width,format,FloatFormat.width,Ieee.double,Ieee.single,top,radix,power,precision,
      infinityCode] at * <;> omega

theorem canonical_pack (w s : Bool) (hn : n ≤ infinityCode w) :
    canonical w (Ieee.pack (format w) s n) = packed w s n := by
  rw [canonical,isNan,pack_clean w s hn,pack_eq _ _ (Nat.lt_of_le_of_lt hn (maxCode w))]
  rfl

theorem encode_fields (w : Bool) (e f : Nat) (he : e ≤ top w) (hf : f < radix w) (s : Bool) :
    negative (encode w s (e * radix w + f)) = s ∧
    exponent (encode w s (e * radix w + f)) = e ∧ fraction (encode w s (e * radix w + f)) = f := by
  have bound : e * radix w + f < 2^(width w - 1) := by
    cases w <;> simp [radix,top,precision,power,width,format,FloatFormat.width,
      Ieee.single,Ieee.double] at * <;> omega
  unfold negative exponent fraction
  rw [encode_nat _ _ _ bound]
  cases w <;> cases s <;>
    simp [signCode,width,format,FloatFormat.width,Ieee.single,Ieee.double,top,radix,power,precision]
      at * <;> omega

#print axioms encode_fields
#print axioms canonical_pack

end LeanExe.X86.Execution.SSE
