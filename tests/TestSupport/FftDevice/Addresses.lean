module

public import TestSupport.FftDevice.Index
public import TestSupport.FftDevice.Store

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX FftVector Partition

structure Selected (p q w : Nat) (l : Local) : Prop where
  row : l.r64 0 = some (.ptr 0 0)
  tw : l.r64 1 = some (.ptr 1 0)
  out : l.r64 3 = some (.ptr 3 0)
  first : l.r64 10 = some (.word (UInt64.ofNat p))
  second : l.r64 11 = some (.word (UInt64.ofNat q))
  phase : l.r64 12 = some (.word (UInt64.ofNat w))

theorem pairs_runs {s : Shape} {o : Oracle} {l : Local} {d j b k : Nat}
    (bound : d+j+1 ≤ 28) (hb : b < 2^d) (hk : k < 2^j)
    (h : Indexed (worker j b k) l) (hr : l.returned = false)
    (size : s.sizes[2]? = some 2)
    (hp : ∀ c, o c 2 0 = mask j) (hd : ∀ c, o c 2 1 = UInt64.ofNat (2^d)) :
    Runs s o l pairs (Selected (point j b k 0) (point j b k 1) (k * 2^d)) := by
  unfold pairs
  refine Runs.next (Runs.load hr (h.ptr 2 (by decide)) size rfl hp rfl) ?_
  refine Runs.next (Runs.load hr (h.ptr 2 (by decide)) size rfl hd rfl) ?_
  refine Runs.next (Runs.bin hr h.index rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr rfl rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.index h.index rfl rfl) ?_
  refine Runs.next (Runs.bin hr rfl rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr rfl rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr rfl rfl rfl rfl) ?_
  obtain ⟨left,right,tw⟩ := positions bound hb hk
  refine Runs.nil hr ⟨h.ptr 0 (by decide), h.ptr 1 (by decide), h.ptr 3 (by decide), ?_, ?_, ?_⟩
  · rw [← left]; rfl
  · rw [← right]; rfl
  · rw [← tw]; rfl

structure Sources (p q w : Nat) (l : Local) : Prop where
  a : l.r64 16 = some (.ptr 0 (offset p))
  b : l.r64 17 = some (.ptr 0 (offset q))
  t : l.r64 18 = some (.ptr 1 (offset w))

structure Addressed (p q w : Nat) (l : Local) : Prop extends Dest p q l, Sources p q w l

theorem addresses_run {s : Shape} {o : Oracle} {l : Local} {p q w : Nat}
    (h : Selected p q w l) (hr : l.returned = false) :
    Runs s o l addresses (Addressed p q w) := by
  unfold addresses
  refine Runs.next (Runs.bin hr h.first rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.second rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.phase rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.row rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.row rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.tw rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.out rfl rfl rfl) ?_
  refine Runs.next (Runs.bin hr h.out rfl rfl rfl) ?_
  refine Runs.nil hr ⟨⟨?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> simp [Local.set64, offset]

#print axioms pairs_runs
#print axioms addresses_run

end Library.Numerics.Fourier.Fft.Radix
