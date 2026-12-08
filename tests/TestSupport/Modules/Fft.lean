module

public import Library.Numerics.Fourier.Fft.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the radix-2 transform, and the case lines that
native Lean computes for them.  An accepted signal of `2 · 2 ^ m` floats leaves the input and the
result allocated after four allocations of `fft`: the input, the table, the bit-reversed copy, and
the second buffer; `ifft` adds the conjugate signal, and `fftBatch` and `ifftBatch` allocate the
input, the table, the result, and two buffers.  A rejected input, which is an input of the wrong
length, the empty array of `fftBatch` and `ifftBatch`, or a signal with a nonfinite part or a mass
above the bound, leaves the input and the empty result after two allocations. -/

namespace Library.Numerics.Fourier.Fft.Cases

open TestSupport.Host

/-- The host's output for an array of floats, by bit patterns. -/
def outF (xs : Array Float) : String :=
  "[" ++ ", ".intercalate (xs.toList.map fun x => toString x.toBits) ++ "]"

/-- `n` complex values: an impulse at position `p`. -/
def impulse (n p : Nat) : List Float :=
  (List.range (2 * n)).map fun i => if i == 2 * p then 1.0 else 0.0

/-- `n` complex values `e ^ (2 π i f j / n)` by the native cosine and sine. -/
def wave (n f : Nat) : List Float :=
  (List.range (2 * n)).map fun i =>
    let θ := 6.283185307179586 * (UInt64.ofNat (f * (i / 2))).toFloat / (UInt64.ofNat n).toFloat
    if i % 2 == 0 then Float.cos θ else Float.sin θ

/-- The signals of the cases: the shared float arrays of lengths 0 to 9, among them arbitrary bit
patterns, infinities, and NaNs; hashed signals of `2 ^ m` values for `m` from 0 to 10 and of
lengths that are not powers of two; an odd length; impulses, a constant, single frequencies, and
the alternating signal; subnormal, large, infinite, and NaN components in accepted lengths; and
signals whose mass `Σ |x_i|` lies below `2 ^ 1000 - 2 ^ 981`, above `2 ^ 1000`, and above the
largest float. -/
def signals : List (List Float) :=
  floatArrays ++
    ([1, 2, 4, 8, 16, 32, 64, 128, 256, 1024].map fun n =>
      (Library.Numerics.Fourier.signal n 1).toList) ++
    ([3, 5, 6, 12, 100].map fun n => (Library.Numerics.Fourier.signal n 2).toList) ++
    [(Library.Numerics.Fourier.signal 4 3).toList ++ [0.5]] ++
    [impulse 8 0, impulse 8 3, impulse 16 15, (List.range 16).map fun i => if i % 2 == 0 then 2.5 else -1.0,
      wave 16 1, wave 32 5, wave 64 31,
      (List.range 32).map fun i => if (i / 2) % 2 == 0 then 1.0 else -1.0,
      (List.range 8).map fun i => if i % 2 == 0 then 5e-324 else -5e-324,
      (List.range 8).map fun i => if i % 3 == 0 then 1e300 else -1e300,
      [1.7976931348623157e308, 0.0, 1.7976931348623157e308, 0.0],
      [1.0, 0.0, inf, 0.0, 2.0, 0.0, 3.0, 0.0], [nan, 1.0, 0.0, 0.0],
      [5e300, 0.0, -5e300, 0.0], [1e301, 0.0, 1e301, 0.0], [0.0, -1e301, 0.0, 1e301]]

/-- Inputs of `fftBatch` and `ifftBatch`: the length `n` of each transform and the signals, among them no signal,
`n = 1`, lengths that are not multiples of `2 n`, `n` that is not a power of two, a NaN and an
infinity in one signal, one signal above the mass bound, and signals each below the bound whose
total mass is above it. -/
def batches : List (UInt64 × List Float) :=
  [(8, []), (1, [1.0, 2.0, 3.0, 4.0]), (2, (Library.Numerics.Fourier.signal 6 4).toList),
    (4, (Library.Numerics.Fourier.signal 12 5).toList),
    (8, (Library.Numerics.Fourier.signal 24 6).toList),
    (16, (Library.Numerics.Fourier.signal 64 7).toList),
    (64, (Library.Numerics.Fourier.signal 128 8).toList),
    (8, (Library.Numerics.Fourier.signal 20 9).toList),
    (8, (Library.Numerics.Fourier.signal 8 9).toList ++ [0.5]),
    (6, (Library.Numerics.Fourier.signal 12 10).toList), (0, []), (0, [1.0, 2.0]),
    (4, impulse 4 1 ++ wave 4 1 ++ [nan, 1.0, inf, 0.0, 0.0, 0.0, 0.0, 0.0]),
    (2, [1.0, 0.0, 0.0, 2.0, 6e300, 0.0, 6e300, 0.0]),
    (2, [6e300, 0.0, 0.0, 0.0, 0.0, 6e300, 0.0, 0.0, -6e300, 0.0, 0.0, 0.0])]

def lines : IO Unit := do
  for xs in signals do
    let a := xs.toArray
    let accepted := (Library.Numerics.Fourier.Fft.fft a).size != 0
    line "fft" "fft" "array-u64" [arrF xs]
      s!"{outF (Library.Numerics.Fourier.Fft.fft a)}|2|{if accepted then 4 else 2}"
    line "fft" "ifft" "array-u64" [arrF xs]
      s!"{outF (Library.Numerics.Fourier.Fft.ifft a)}|2|{if accepted then 5 else 2}"
  for (n, xs) in batches do
    let a := xs.toArray
    let r := Library.Numerics.Fourier.Fft.fftBatch n a
    let accepted := r.size != 0
    line "fft" "fftBatch" "array-u64" [u n, arrF xs] s!"{outF r}|2|{if accepted then 5 else 2}"
    let ri := Library.Numerics.Fourier.Fft.ifftBatch n a
    line "fft" "ifftBatch" "array-u64" [u n, arrF xs]
      s!"{outF ri}|2|{if ri.size != 0 then 5 else 2}"

end Library.Numerics.Fourier.Fft.Cases
