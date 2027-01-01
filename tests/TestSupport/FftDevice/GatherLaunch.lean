module

public import TestSupport.FftDevice.GatherRead
public import TestSupport.FftDevice.Sequence

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Radix.Gather

open LeanExe.PTX FftVector Partition

def pass (code : LeanExe.PTX.Module) (m : Nat) (input scratch : Array UInt64) : Launch :=
  ⟨code, [input, coefficients m, indices m], scratch, blocks m, block m⟩

variable {xs : Array Float} {d g : Nat} {scratch : Array UInt64}

private theorem prepare_runs (h : Admissible xs (d+1)) (hg : g < 2^d) :
    let m := d+1
    let n := 2^m
    let v := samples xs m 1
    Runs (threadShape [2*n, 2*(n/2), n/2] (2*n) (block m) g)
      (inputOracle [words n (sample xs), coefficients m, indices m]) Local.initial prepare
      (Calculated (2*g) (2*g+1) (v (2*g)) (v (2*g+1))) := by
  have hm := h.small
  have small : 2^(d+1) ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) hm
  have half : 2^(d+1)/2 = (2:Nat)^d := by rw [pow_succ]; omega
  have lt : g < 2^(d+1)/2 := half.symm ▸ hg
  have pos : 0 < 2^(d+1)/2 := by omega
  obtain ⟨bp,bf⟩ := block_bounds (d+1)
  have step := (h.stage (d := d) (j := 0) rfl).step g hg 0 (by decide)
  simp only [point, pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_add] at step
  have left := step 0 (by decide)
  simp only [Nat.add_zero] at left
  dsimp only
  rw [left, step 1 (by decide)]
  have reads (i : Nat) (hi : i < 2^(d+1)) :
      samples xs (d+1) 0 i = sample xs (Exact.bitrev (d+1) i) :=
    sample_copy xs (by omega) hi
  rw [reads _ (by omega), reads _ (by omega)]
  unfold prepare
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  refine Runs.append (index_runs rfl bp (by omega) (by omega)) fun _ h₁ hr₁ => ?_
  refine Runs.append (lookup_runs hm lt h₁ hr₁ rfl ?_) fun _ h₂ hr₂ => ?_
  · simp [inputOracle, entry lt]
  refine Runs.append (addresses_run h₂ hr₂) fun _ ⟨out,src⟩ hr₃ => ?_
  refine Runs.append (load_at (params := indices (d+1)) (u := sample xs) (tw := factors (d+1))
    out src hr₃ (by rw [indices_size]; rfl) (Exact.bitrev_lt _ _) (Exact.bitrev_lt _ _)
    pos small) fun _ h₄ hr₄ => compute_runs h₄ hr₄

theorem pass_meets (h : Admissible xs (d+1)) (sz : scratch.size = 2 * 2^(d+1)) :
    (pass kernel (d+1) (xs.map Float.toBits) scratch).Meets (data xs (d+1) 1) := by
  let m := d+1
  let L := pass kernel m (words (2^m) (sample xs)) scratch
  have small : 2^m ≤ (2:Nat)^28 := Nat.pow_le_pow_right (by decide) h.small
  have sizes : L.inputs.map (·.size) = [2*2^m, 2*(2^m/2), 2^m/2] := by
    simp [L, pass, coefficients]
  have run : Workers L d 0 (samples xs m 1) := by
    intro g hg k hk
    have : k = 0 := by simpa using hk
    subst k
    simp only [point, worker, pow_zero, Nat.mul_one, Nat.add_zero]
    have hx : 2*g < 2^m := by unfold m; rw [pow_succ]; omega
    have hy : 2*g+1 < 2^m := by unfold m; rw [pow_succ]; omega
    exact finish sizes rfl sz rfl (pre := prepare) rfl hx hy small
      (h.finite (by omega) _ hx) (h.finite (by omega) _ hy) (prepare_runs h hg)
  have ok := run.meets sz (dimension m)
  unfold L samples at ok
  rw [words_sample h.size, words_sample (row_size xs 1 h.small)] at ok
  exact ok

#print axioms pass_meets

end Library.Numerics.Fourier.Fft.Radix.Gather
