module

public import TestSupport.FftDevice.Bound

@[expose] public section

/-! One launch per stage.  Each launch uses the previous input buffer as its next destination. -/

namespace Library.Numerics.Fourier.Fft.Radix

open LeanExe.PTX

def block (m : Nat) := 2 ^ min 8 (m-1)
def blocks (m : Nat) := 2 ^ (m-1-min 8 (m-1))

def coefficients (m : Nat) := words (2^m/2) (factors m)

def settings (m j : Nat) := #[mask j, UInt64.ofNat (2^(m-1-j))]

def pass (code : LeanExe.PTX.Module) (m j : Nat) (input scratch : Array UInt64) : Launch :=
  ⟨code, [input, coefficients m, settings m j], scratch, blocks m, block m⟩

def Sequence (code : LeanExe.PTX.Module) (m : Nat) :
    Nat → Nat → Array UInt64 → Array UInt64 → Array UInt64 → Prop
  | 0, _, input, _, output => output = input
  | r+1, j, input, scratch, output =>
    ∃ next : Array UInt64, next.size = scratch.size ∧
      (pass code m j input scratch).Meets next ∧ Sequence code m r (j+1) next input output

def data (xs : Array Float) (m j : Nat) := (row xs m j).map Float.toBits

theorem block_bounds (m : Nat) : 0 < block m ∧ block m ≤ 256 := by
  exact ⟨by unfold block; positivity,
    Nat.pow_le_pow_right (n := 2) (by decide) (min_le_left 8 (m-1))⟩

theorem dimension (m : Nat) : blocks m * block m = 2^(m-1) := by
  rw [blocks, block, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]

variable {xs : Array Float} {m j : Nat}

theorem data_size (xs : Array Float) (j : Nat) (hm : m ≤ 28) :
    (data xs m j).size = 2 * 2^m := by rw [data, Array.size_map, row_size xs j hm]

theorem Admissible.pass_meets (h : Admissible xs m) (hj : j < m)
    {scratch : Array UInt64} (sz : scratch.size = 2 * 2^m) :
    (pass kernel m j (data xs m j) scratch).Meets (data xs m (j+1)) := by
  obtain ⟨d,rfl⟩ : ∃ d, m = d+j+1 := ⟨m-j-1,by omega⟩
  obtain ⟨pos,fits⟩ := block_bounds (d+j+1)
  have dim := dimension (d+j+1)
  have ok := (h.stage (d := d) (j := j) rfl).meets pos (by omega) sz
    (blocks := blocks (d+j+1)) (by simpa using dim)
  unfold launch buffers samples at ok
  rw [words_sample (row_size xs j h.small), words_sample (row_size xs (j+1) h.small)] at ok
  unfold pass settings
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact ok

theorem Admissible.sequence (h : Admissible xs m) (r : Nat) (hj : j + r = m)
    {scratch : Array UInt64} (sz : scratch.size = 2 * 2^m) :
    Sequence kernel m r j (data xs m j) scratch (data xs m m) := by
  induction r generalizing j scratch with
  | zero =>
    rw [Sequence, show j = m by omega]
  | succ r ih =>
    exact ⟨_, (data_size xs (j+1) h.small).trans sz.symm, h.pass_meets (by omega) sz,
      ih (by omega) (data_size xs j h.small)⟩

def Transforms (code : LeanExe.PTX.Module) : Prop :=
  ∀ (xs : Array Float) (m : Nat), Admissible xs m →
    (∀ j < m, ∀ scratch : Array UInt64, scratch.size = 2 * 2^m →
      (pass code m j (data xs m j) scratch).Meets (data xs m (j+1))) ∧
    (∀ scratch : Array UInt64, scratch.size = 2 * 2^m →
      Sequence code m m 0 ((copy xs m).map Float.toBits) scratch ((fft xs).map Float.toBits)) ∧
    (fft xs).size = 2 * 2^m ∧
    ∀ k < 2^m, ApproxAt (fft xs) k (Exact.fft m (sig xs) k) (radius xs m)

theorem transforms : Transforms kernel := by
  intro xs m h
  have hm := h.small
  have eq : fft xs = row xs m m := fft_eq_bufs xs m h.size (by omega) h.accepted
  refine ⟨fun j hj _ sz => h.pass_meets hj sz, ?_, eq ▸ ?_, fft_radius xs m h.size hm h.accepted⟩
  · intro scratch sz
    rw [eq]
    exact h.sequence m (Nat.zero_add m) sz
  · exact row_size xs m hm

#print axioms transforms

end Library.Numerics.Fourier.Fft.Radix
