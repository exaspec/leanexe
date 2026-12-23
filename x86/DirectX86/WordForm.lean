module

public import DirectX86.NearForm
public import DirectX86.Receive

@[expose] public section

namespace LeanExe.X86.Native.Bytes
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo

set_option maxRecDepth 12000

theorem little {k n : Nat} (bound : n < 2^(8*k)) :
    (le k n).map UInt8.toBitVec = Bits.toBytes (BitVec.ofNat (8*k) n) := by
  simp only [le, Bits.toBytes, Nat.mul_div_cancel_left _ (by decide : 0 < 8), List.map_map]
  apply List.map_congr_left
  intro i _
  apply BitVec.eq_of_toNat_eq
  change (n >>> (8*i)) % 256 = (Bits.lane (BitVec.ofNat (8*k) n) 8 i).toNat
  simp only [Bits.lane, Bits.slice, Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem word_map {n : Nat} (bound : n < 2^32) :
    (word n).map UInt8.toBitVec = Bits.toBytes (BitVec.ofNat 32 n) :=
  little (k := 4) bound

theorem combine (a b c d : UInt8) :
    word (a.toNat + 256*(b.toNat + 256*(c.toNat + 256*d.toNat))) = [a,b,c,d] := by
  let w := a.toNat + 256*(b.toNat + 256*(c.toNat + 256*d.toNat))
  change [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] = _
  have reduce (x : Nat) : x.toUInt8.toNat = x % 256 := rfl
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj, reduce, Nat.shiftRight_eq_div_pow]
  unfold w
  omega

theorem read_lt (code : ByteArray) (p : Nat) : readWord code p < 2^32 := by
  have fits (a b c d : UInt8) : a.toNat + 256*(b.toNat + 256*(c.toNat + 256*d.toNat)) < 2^32 := by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    omega
  exact fits _ _ _ _

open Interval

theorem read_slice {im : Image} {p : Nat} (fits : p+4 ≤ im.code.size) :
    Slice im p (word (readWord im.code p)) := by
  let b (i : Nat) := im.code.data[p+i]?.getD 0
  have one (i : Nat) (hi : i < 4) : im.code.data[p+i]? = some (b i) := by
    unfold b
    rw [Array.getElem?_eq_getElem (by simpa only [ByteArray.size_data] using
      (show p+i < im.code.size by omega))]
    rfl
  unfold readWord
  rw [combine]
  refine ⟨fits, ?_⟩
  intro i hi
  change i < 4 at hi
  rw [one _ hi]
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | k+4 => omega

#print axioms little
#print axioms read_slice

end LeanExe.X86.Native.Bytes
