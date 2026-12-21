module

public import DirectX86.DiskAccess
public import DirectX86.ElfText

@[expose] public section

namespace LeanExe.X86.Link.Disk

open LeanExe.FileNat Native Native.Object

variable {o : Disk} {p n : Nat} {xs ys : List UInt8}

def Has (o : Disk) (p : Nat) (xs : List UInt8) : Prop :=
  o.bytes p xs.length = xs

theorem whole (o : Disk) : o.Has 0 o.contents.data.toList := by
  simp [Has, contents, bytes]

theorem Has.split (h : o.Has p (xs ++ ys)) : o.Has p xs ∧ o.Has (p + xs.length) ys := by
  unfold Has at *
  rw [List.length_append,o.split] at h
  exact ⟨List.append_inj_left h (by simp [bytes]),List.append_inj_right h (by simp [bytes])⟩

theorem read_le (o : Disk) (p n : Nat) : le n (o.read p n) = o.bytes p n := by
  refine List.map_congr_left fun i mem => ?_
  rw [← read_byte o (List.mem_range.mp mem) p]
  apply UInt8.toNat_inj.mp
  simp [byteAt,Nat.shiftRight_eq_div_pow,Nat.pow_mul, show 2^8 = 256 by rfl]

theorem Has.word (h : o.Has p (q n)) (fits : n < 256^8) : o.read p 8 = n := by
  have small : o.read p 8 < 256^8 := Nat.mod_lt _ (by decide)
  apply le_injective small fits
  rw [read_le]
  exact h

#print axioms Has.split
#print axioms Has.word

end LeanExe.X86.Link.Disk
