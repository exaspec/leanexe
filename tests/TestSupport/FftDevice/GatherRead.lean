module

public import TestSupport.FftDevice.Gather
public import TestSupport.FftDevice.Load

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix.Gather

open LeanExe.PTX

private theorem address {m g : Nat} (hm : m ≤ 28) (hg : g < 2^m/2) :
    wordAt (2^m/2) (0 + UInt64.ofNat g * 8) 0 = some g := by
  have small : 2^m ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) hm
  have addr : (UInt64.ofNat g * 8).toNat = g * 8 := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' (by change g < 2^64; omega)]
    change g * 8 % 2^64 = g * 8
    exact Nat.mod_eq_of_lt (by omega)
  simp only [wordAt, UInt64.zero_add, addr, UInt64.reduceToNat]
  rw [ite_eq_left (by omega)]
  exact congrArg some (by omega)

private theorem dest_offsets (g : Nat) :
    offset (2*g) = UInt64.ofNat g * 32 ∧ offset (2*g+1) = UInt64.ofNat g * 32 + 16 := by
  simp only [offset, Nat.mul_comm 2 g, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_mul,
    UInt64.mul_assoc]
  exact ⟨rfl, rfl⟩

structure Fetched (g x y : Nat) (l : Local) : Prop extends Indexed g l where
  first : l.r64 8 = some (.word (UInt64.ofNat x))
  second : l.r64 9 = some (.word (UInt64.ofNat y))

theorem lookup_runs {s : Shape} {o : Oracle} {l : Local} {m g : Nat}
    (hm : m ≤ 28) (hg : g < 2^m/2)
    (h : Indexed g l) (hr : l.returned = false)
    (size : s.sizes[2]? = some (2^m/2)) (hp : ∀ c, o c 2 g = pair m g) :
    Runs s o l lookup (Fetched g (Exact.bitrev m (2*g)) (Exact.bitrev m (2*g+1))) := by
  have small : 2^m ≤ (2:Nat)^32 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨lo,hi⟩ := unpack ((Exact.bitrev_lt m (2*g)).trans_le small)
    ((Exact.bitrev_lt m (2*g+1)).trans_le small)
  unfold lookup
  refine Runs.next (Runs.bin hr h.index rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr (h.ptr 2 (by decide)) rfl rfl rfl) ?_
  refine Runs.next (Runs.load hr rfl size (address hm hg) hp rfl) ?_
  refine Runs.next (Runs.bin hr rfl rfl rfl rfl) ?_
  refine Runs.next (Runs.shift hr rfl rfl rfl) ?_
  refine Runs.nil hr ⟨⟨fun j hj => ?_, h.index⟩,?_,?_⟩
  · simpa [Local.set64, show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ 7 by omega,
      show j ≠ 8 by omega, show j ≠ 9 by omega] using h.ptr j hj
  · rw [← lo]; rfl
  · rw [← hi]; rfl

theorem addresses_run {s : Shape} {o : Oracle} {l : Local} {g x y : Nat}
    (h : Fetched g x y l) (hr : l.returned = false) :
    Runs s o l addresses fun a => Dest (2*g) (2*g+1) a ∧ Sources x y 0 a := by
  unfold addresses
  refine Runs.next (Runs.bin hr h.first rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.second rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.index rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr rfl rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr (h.ptr 0 (by decide)) rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr (h.ptr 0 (by decide)) rfl rfl rfl) ?_
  refine Runs.next (Runs.mov hr (h.ptr 1 (by decide)) rfl) ?_
  refine Runs.next (Runs.bin hr (h.ptr 3 (by decide)) rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr (h.ptr 3 (by decide)) rfl rfl rfl) ?_
  obtain ⟨left,right⟩ := dest_offsets g
  refine Runs.nil hr ⟨⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · simp [Local.set64, left]
  · simp [Local.set64, right]
  · simp [Local.set64, offset]
  · simp [Local.set64, offset]
  · rfl

#print axioms lookup_runs
#print axioms addresses_run

end Library.Numerics.Fourier.Fft.Radix.Gather
