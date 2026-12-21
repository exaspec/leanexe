module

public import DirectX86.EntryCharge
public import DirectX86.CallMemory

@[expose] public section

open X86 X86.User X86.Demo

namespace LeanExe.X86.Execution
open Dispatch Slot

private theorem value_cons (b : Byte) (bs : List Byte) :
    Encode.valueOf (b :: bs) = b.toNat + 256 * Encode.valueOf bs := rfl

private theorem value_lt (bs : List Byte) : Encode.valueOf bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [value_cons, List.length_cons, Nat.pow_succ]
    have small : b.toNat < 256 := BitVec.isLt b
    omega

theorem bytes_eq_of_value_eq {xs ys : List Byte} (len : xs.length = ys.length)
    (same : Encode.valueOf xs = Encode.valueOf ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [value_cons, value_cons] at same
      have sx : x.toNat < 256 := BitVec.isLt x
      have sy : y.toNat < 256 := BitVec.isLt y
      have eq : x = y := BitVec.eq_of_toNat_eq (by change x.toNat = y.toNat; omega)
      rw [eq, ih (by simpa using len) (by omega)]

theorem realize {bs : List Byte} (len : bs.length = 8) :
    (Bits.ofBytes 64 bs).toBytes = bs := by
  apply bytes_eq_of_value_eq
  · rw [Encode.length_toBytes, len]
  rw [Encode.valueOf_toBytes (by decide)]
  have lt := value_lt bs
  rw [len] at lt
  exact Nat.mod_eq_of_lt (show Encode.valueOf bs < 2^64 from lt)

variable {X : Setting} {v w : MachineView} {a : Nat}

theorem mapped.refresh {bs : List Byte} (h : mapped X v a bs) (eq : w.kernel = v.kernel) :
    ∃ cs, cs.length = bs.length ∧ mapped X w a cs := by
  induction bs generalizing a with
  | nil => exact ⟨[], rfl, fun _ _ => .nil⟩
  | cons b bs ih =>
    obtain ⟨p, rd, _, _⟩ := (h .read (.inl rfl)).head
    obtain ⟨cs, size, tail⟩ := ih (a := a+1) fun k ok => (h k ok).tail
    refine ⟨w.mem.get p :: cs, by simp only [List.length_cons, size], ?_⟩
    intro k ok
    obtain ⟨q, found, _, allowed⟩ := (h k ok).head
    cases AddressSpace.address_unique rd found
    exact .cons (by rw [eq]; exact found) rfl allowed (tail k ok)

theorem word.refresh {x : U64} (h : word X v a x) (eq : w.kernel = v.kernel) :
    ∃ y, word X w a y := by
  obtain ⟨cs, len, held⟩ := mapped.refresh h eq
  refine ⟨Bits.ofBytes 64 cs, ?_⟩
  unfold word
  rw [realize len]
  exact held

theorem word.unique {x y : U64} (hx : word X v a x) (hy : word X v a y) : x = y := by
  have right := (hy .read (.inl rfl)).values
  have eq : x.toBytes = y.toBytes := ((hx .read (.inl rfl)).values).symm.trans right
  have same := congrArg Encode.valueOf eq
  rw [Encode.valueOf_toBytes (by decide), Encode.valueOf_toBytes (by decide)] at same
  exact BitVec.eq_of_toNat_eq same

#print axioms realize
#print axioms word.refresh
#print axioms word.unique

end LeanExe.X86.Execution
