module

public import DirectX86.ElfText
public import LeanExe.Encoding.DecodeCorrect.Instructions

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm.Encoding.Decoder

abbrev Bytes := List UInt8

def readWord : Parser Nat := UInt64.toNat <$> fixed64

def readPadded (n : Nat) : Parser Bytes := (·.take n) <$> take ((n+7)/8*8)

def readBlob : Parser Bytes := do readPadded (← readWord)

def padding (bs : Bytes) := bs ++ List.replicate ((8 - bs.length % 8) % 8) (0 : UInt8)

theorem read_word {n : Nat} (fits : n < 256^8) : Parses readWord (q n) n := by
  have small : (UInt64.ofNat n).toNat = n := Nat.mod_eq_of_lt fits
  have same : Wasm.Encoding.Spec.littleEndian64 (UInt64.ofNat n) = q n := by
    unfold Wasm.Encoding.Spec.littleEndian64 q le
    rw [small]
    apply List.map_congr_left
    intro i _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  have h := ((parses_fixed64 (UInt64.ofNat n)).cast same).map (f := UInt64.toNat)
  rw [small] at h
  exact h

theorem read_padded (bs : Bytes) : Parses (readPadded bs.length) (padding bs) bs := by
  have len : (padding bs).length = (bs.length+7)/8*8 := by
    simp only [padding, List.length_append, List.length_replicate]
    omega
  have data := parses_take (padding bs)
  rw [len] at data
  have read := data.map (f := fun x => x.take bs.length)
  rw [show (padding bs).take bs.length = bs by simp [padding]] at read
  exact read

theorem read_blob {bs : Bytes} (fits : bs.length < 256^8) :
    Parses readBlob (q bs.length ++ padding bs) bs :=
  (read_word fits).bind (f := readPadded) (read_padded bs)

theorem many_read {α : Type} {p : Parser α} {encode : α → Bytes} {P : α → Prop} {xs : List α}
    (one : ∀ x, P x → (encode x).length < 256^8 → Parses p (encode x) x)
    (valid : ∀ x ∈ xs, P x) (fits : (xs.flatMap encode).length < 256^8) :
    Parses (many p xs.length) (xs.flatMap encode) xs := by
  induction xs with
  | nil => exact .pure' _
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append] at fits
    rw [List.length_cons, many, List.flatMap_cons]
    refine Parses.bind (one x (valid _ List.mem_cons_self) (by omega)) ?_
    exact Parses.bind_nil (ih (fun z hz => valid z (List.mem_cons_of_mem _ hz)) (by omega)) (.pure' _)

theorem count_bound {α : Type} {encode : α → Bytes} (nonempty : ∀ x, 0 < (encode x).length)
    (xs : List α) : xs.length ≤ (xs.flatMap encode).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := nonempty x
    omega

end LeanExe.X86.Native.Object.Info
