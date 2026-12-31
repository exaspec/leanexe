module

public import Library.Numerics.Fourier.Fft.BatchStages
public import Library.Numerics.Fourier.Fft.BatchMaster

@[expose] public section

namespace Library.Numerics.Fourier.Fft

namespace Partition

open LeanExe.Dialect

@[inline] def batchWith (step : Array (Float × Float) → UInt64 → UInt64 → Array Float →
      Array Float → Array Float)
    (inv half : Array UInt64) (n : UInt64) (xs : Array Float)
    (load : UInt64 → UInt64 → Array Float → Array Float)
    (store : UInt64 → Array Float → Array Float → Array Float) : Array Float :=
  let m := levels n
  let ok := LeanExe.loop (xs.size.toUInt64 / (2 * n)) true fun c ok =>
    ok && massOk xs (2 * n * c) (2 * n)
  if (1 : UInt64) <<< m == n && xs.size.toUInt64 % (2 * n) == 0 && xs.size.toUInt64 != 0 &&
      ok then
    let tw := LeanExe.build (n / 2) fun t => twiddleWith inv half n t
    process step tw (xs.size.toUInt64 / (2 * n)) n m (LeanExe.build xs.size.toUInt64 fun _ => 0.0)
      (fun c => load m (2 * n * c)) (fun c => store (2 * n * c))
  else #[]

def forward (inv half : Array UInt64) (n : UInt64) (xs : Array Float) : Array Float :=
  batchWith stage inv half n xs (fun m => loadBlock xs m n)
    (fun base src => storeBlock src n base)

def inverse (inv half : Array UInt64) (n : UInt64) (xs : Array Float) : Array Float :=
  let nf := n.toFloat
  batchWith stage inv half n xs (fun m => loadConj xs m n)
    (fun base src => storeScaled src n base nf)

theorem batch_eq (inv half : Array UInt64) (n : UInt64) (xs : Array Float) (hs : xs.size < 2 ^ 62)
    (load : UInt64 → UInt64 → Array Float → Array Float)
    (store : UInt64 → Array Float → Array Float → Array Float)
    (size : ∀ m base (x : Array Float), x.size = (2 * n).toNat →
      (load m base x).size = (2 * n).toNat) :
    batchWith stage inv half n xs load store = batchWith stageInto inv half n xs load store := by
  unfold batchWith
  dsimp only
  split
  · rename_i good
    obtain ⟨m, b, hn, sz, hb⟩ : ∃ m b : ℕ, n.toNat = 2 ^ m ∧ xs.size = 2 * 2 ^ m * b ∧ 0 < b := by
      by_contra no
      rw [batch_rejects n xs (by omega) no, Bool.false_and] at good
      contradiction
    have h : 2 ^ m ≤ xs.size := by
      have := Nat.le_mul_of_pos_right (2 * 2 ^ m) hb
      omega
    have hm : m < 62 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_lt hs)
    have eq : n = UInt64.ofNat (2^m) := by rw [← hn]; simp
    subst n
    rw [levels_pow m (by omega)]
    exact process_eq _ _ hm _ _ _ (fun _ _ => size _ _ _)
  · rfl

theorem forward_eq (inv half : Array UInt64) (n : UInt64) (xs : Array Float)
    (hs : xs.size < 2 ^ 62) : forward inv half n xs = fftBatchWith inv half n xs := by
  unfold forward
  refine (batch_eq _ _ _ _ hs _ _ ?_).trans rfl
  intro m base x hx
  exact (loop_set (2*n) x (fun i => xs[(base + (2 * reverse m (i / 2) + i % 2)).toNat]!)
    hx.ge).1.trans hx

theorem inverse_eq (inv half : Array UInt64) (n : UInt64) (xs : Array Float)
    (hs : xs.size < 2 ^ 62) : inverse inv half n xs = ifftBatchWith inv half n xs := by
  unfold inverse
  dsimp only
  refine (batch_eq _ _ _ _ hs _ _ ?_).trans rfl
  intro m base x hx
  exact (loop_set (2*n) x (fun i =>
    if i % 2 == 0 then xs[(base + (2 * reverse m (i / 2) + i % 2)).toNat]!
    else -xs[(base + (2 * reverse m (i / 2) + i % 2)).toNat]!) hx.ge).1.trans hx

#print axioms forward_eq
#print axioms inverse_eq

end Partition

end Library.Numerics.Fourier.Fft
