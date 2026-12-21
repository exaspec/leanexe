module

public import DirectX86.Assembler
public import LeanExe.FileNat

@[expose] public section

namespace LeanExe.X86.Native
open LeanExe.FileNat

structure PackedText where
  size : Nat
  value : Nat
  deriving DecidableEq

namespace PackedText

def pack (code : ByteArray) : PackedText :=
  ⟨code.size, natOfBytes code.data.toList⟩

theorem injective {x y : ByteArray} (h : pack x = pack y) : x = y := by
  have size := congrArg size h
  have val := congrArg value h
  change x.data.size = y.data.size at size
  change natOfBytes x.data.toList = natOfBytes y.data.toList at val
  apply ByteArray.ext
  apply Array.toList_inj.mp
  apply List.ext_getElem
  · simpa using size
  intro i hi hj
  rw [← byteAt_natOfBytes _ i hi, val, byteAt_natOfBytes _ i hj]

theorem append (xs ys : List UInt8) :
    natOfBytes (xs ++ ys) = natOfBytes xs + 256 ^ xs.length * natOfBytes ys := by
  induction xs with
  | nil => simp [natOfBytes]
  | cons b xs ih =>
    simp only [List.cons_append, natOfBytes, List.length_cons, ih, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ xs.length)]

private theorem bound (xs : List UInt8) : natOfBytes xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [natOfBytes]
  | cons b xs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    rw [natOfBytes, List.length_cons, Nat.pow_succ, Nat.mul_comm (256 ^ xs.length)]
    have := Nat.mul_le_mul_left 256 (show natOfBytes xs + 1 ≤ 256 ^ xs.length from ih)
    omega

theorem cut (xs : List UInt8) (i : Nat) (hi : i ≤ xs.length) :
    natOfBytes (xs.take i) = natOfBytes xs % 256 ^ i ∧
    natOfBytes (xs.drop i) = natOfBytes xs / 256 ^ i := by
  have len : (xs.take i).length = i := by simp [List.length_take, hi]
  have lt := bound (xs.take i)
  rw [len] at lt
  have split := append (xs.take i) (xs.drop i)
  rw [List.take_append_drop, len] at split
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
    Nat.add_mul_div_left _ _ (by exact Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt lt, Nat.zero_add]
  exact ⟨rfl, rfl⟩

def emit (c : PackedText) (xs : List UInt8) : PackedText :=
  ⟨c.size + xs.length, c.value + 256 ^ c.size * natOfBytes xs⟩

theorem pack_emit (c : ByteArray) (xs : List UInt8) :
    pack (emitChunk xs c) = (pack c).emit xs := by
  simp only [pack, emit, emitChunk, ByteArray.size, Array.size, append, List.length_append]

def replace32 (c : PackedText) (i n : Nat) : PackedText :=
  ⟨c.size, c.value % 256 ^ i +
    256 ^ i * (natOfBytes (word n) + 256 ^ 4 * (c.value / 256 ^ (i+4)))⟩

private theorem four (c : ByteArray) (i n : Nat) :
    put32 c i n =
      ((((c.set! i ((n >>> (8*0)).toUInt8)).set! (i+1) ((n >>> (8*1)).toUInt8)).set!
        (i+2) ((n >>> (8*2)).toUInt8)).set! (i+3) ((n >>> (8*3)).toUInt8)) := by
  simp only [put32, Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem placed (c : ByteArray) (i n : Nat) (room : i + 4 ≤ c.size) :
    (put32 c i n).data.toList =
      c.data.toList.take i ++ (word n ++ c.data.toList.drop (i+4)) := by
  have len : i + 4 ≤ c.data.toList.length := by simpa using room
  rw [four]
  have set (x : ByteArray) (j : Nat) (b : UInt8) :
      (x.set! j b).data.toList = x.data.toList.set j b :=
    Array.toList_setIfInBounds
  simp only [set]
  generalize c.data.toList = xs at *
  have size : (xs.take i).length = i := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have rest : 4 ≤ (xs.drop i).length := by rw [List.length_drop]; omega
  rw [← List.drop_drop]
  conv =>
    lhs
    rw [← List.take_append_drop i xs]
  generalize xs.take i = left at *
  generalize xs.drop i = right at *
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
      List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega), size]
  rcases right with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩ <;> try contradiction
  simp only [Nat.sub_self, Nat.add_sub_cancel_left]
  rfl

theorem pack_put32 (c : ByteArray) (i n : Nat) (room : i + 4 ≤ c.size) :
    pack (put32 c i n) = (pack c).replace32 i n := by
  have h : i+4 ≤ c.data.toList.length := by simpa using room
  have size : (put32 c i n).size = c.size := by
    simp [four]
  rw [pack, placed c i n room, size, append, append, List.length_take,
    Nat.min_eq_left (by omega), (cut _ i (by omega)).1, (cut _ _ h).2]
  rfl

#print axioms injective
#print axioms pack_emit
#print axioms pack_put32

end PackedText
end LeanExe.X86.Native
