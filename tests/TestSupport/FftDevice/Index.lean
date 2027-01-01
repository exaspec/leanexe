module

public import TestSupport.FftDevice.Radix
public import TestSupport.FftVector.Layout

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX FftVector Partition

def mask (j : Nat) := UInt64.ofNat (2^j - 1)

theorem local_index {d j b k : Nat} (bound : d+j+1 ≤ 28) (hb : b < 2^d) (hk : k < 2^j) :
    UInt64.ofNat (worker j b k) &&& mask j = UInt64.ofNat k := by
  have large : 2^(d+j) ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) (by omega)
  have small : 2^j ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) (by omega)
  have h := worker_lt hb hk
  apply UInt64.toNat_inj.mp
  have sz : UInt64.size = 2^64 := rfl
  rw [mask, UInt64.toNat_and, UInt64.toNat_ofNat_of_lt' (by omega),
    UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega),
    Nat.and_two_pow_sub_one_eq_mod, worker, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

theorem positions {d j b k : Nat} (bound : d+j+1 ≤ 28) (hb : b < 2^d) (hk : k < 2^j) :
    let g := UInt64.ofNat (worker j b k)
    let r := g &&& mask j
    let p := g + g - r
    p = UInt64.ofNat (point j b k 0) ∧ p + (mask j + 1) = UInt64.ofNat (point j b k 1) ∧
      r * UInt64.ofNat (2^d) = UInt64.ofNat (k * 2^d) := by
  dsimp only
  rw [local_index bound hb hk]
  have first : UInt64.ofNat (worker j b k) + UInt64.ofNat (worker j b k) - UInt64.ofNat k =
      UInt64.ofNat (point j b k 0) := by
    rw [← UInt64.ofNat_add, ← UInt64.ofNat_sub (by unfold worker; omega)]
    congr 1
    simp only [worker, point, Nat.add_zero, Nat.mul_assoc]
    omega
  have wid : mask j + 1 = UInt64.ofNat (2^j) := by
    change UInt64.ofNat (2^j - 1) + UInt64.ofNat 1 = UInt64.ofNat (2^j)
    rw [← UInt64.ofNat_add, Nat.sub_add_cancel (show 1 ≤ 2^j from Nat.one_le_two_pow)]
  rw [first, wid, ← UInt64.ofNat_add, ← UInt64.ofNat_mul]
  refine ⟨rfl, congrArg _ ?_, rfl⟩
  simp [point, Nat.add_mul]
  omega

structure Indexed (g : Nat) (l : Local) : Prop where
  ptr : ∀ j < 4, l.r64 j = some (.ptr j 0)
  index : l.r64 4 = some (.word (UInt64.ofNat g))

theorem index_runs {o : Oracle} {sizes : List Nat} {size block g : Nat}
    (len : sizes.length = 3) (pos : 0 < block) (fits : block < 2^32) (small : g < 2^32) :
    Runs (threadShape sizes size block g) o Local.initial (paramCode 0 4 ++ indexCode)
      (Indexed g) := by
  let s := threadShape sizes size block g
  refine Runs.append (params_runs 0 4 Local.initial rfl (by change 4 ≤ sizes.length + 1; omega))
    fun a ⟨ptr,_⟩ hr => ?_
  let l3 := ((a.set32 0 s.ctaid).set32 1 s.ntid).set32 2 s.tid
  let l4 := l3.set64 4 (.word s.tid.toUInt64)
  let l5 := l4.set64 4 (.word (UInt64.ofNat g))
  have eq : s.ctaid.toUInt64 * s.ntid.toUInt64 + s.tid.toUInt64 = UInt64.ofNat g :=
    index_eq pos fits (lt_of_le_of_lt (Nat.div_le_self g block) small) (by omega)
  unfold indexCode
  refine Runs.next (Runs.step hr (fun _ => rfl) hr rfl) ?_
  refine Runs.next (Runs.step hr (fun _ => rfl) hr rfl) ?_
  refine Runs.next (Runs.step hr (fun _ => rfl) hr rfl) ?_
  refine Runs.next (Runs.step (l' := l4) hr (fun _ => rfl) hr rfl) ?_
  refine Runs.step (l' := l5) hr (fun evs => ?_) hr ⟨fun j hj => ?_, rfl⟩
  · unfold l5
    rw [← eq]
    rfl
  · simpa [l5, l4, l3, Local.set32, Local.set64, show j ≠ 4 by omega] using ptr j hj

#print axioms index_runs

end Library.Numerics.Fourier.Fft.Radix
