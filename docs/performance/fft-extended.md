# Optional FFT modules

After a checked `make build`, `make -j4 fft-extended` emits four O3 Wasm files into `build/fft/`, proves their execution and numerical bounds, and tests them in Wasmtime.  `make fft-extended-files` stops after checking the files.  The [standard FFT module](../../Library/Numerics/Fourier/Fft/README.md) keeps its four exports.  The [paired SIMD module](fft-simd.md) has a separate in-place interface.

## Calls

A complex array holds consecutive binary64 pairs, real part first.  Matrix rows are contiguous.  A forward transform uses a negative exponent.  An inverse divides by the number of points.  Each transform returns a new array.  An empty array reports rejection.  All integer arguments have type `UInt64`.

| File | Principal calls | Shape |
| --- | --- | --- |
| [Plan calls](../../tests/fft/PlansFiles.lean) in `plans.wasm` | `grouped(x)`, `unGrouped(x)` | Forward and inverse on `n = 2^m` complex points, `m < 28` |
| `plans.wasm` | `prepare(n)`, `planned(p, x)`, `unPlanned(p, x)` | The same transforms using the table returned by `prepare(n)` |
| [Real transforms](../../tests/fft/RealFiles.lean) in `real.wasm` | `real(x)`, `inverseReal(z)` | `2n` real samples and `n + 1` complex bins, `n = 2^m`, `m < 28` |
| [Matrix transforms](../../tests/fft/RectangleFiles.lean) in `rectangle.wasm` | `rectangle(x, a, b)`, `rowsCols(x, a, b)`, `undoRows(x, a, b)` | Two forward implementations and one inverse for `2^a` rows of `2^b` complex points, `a, b ≤ 28` |
| [General transforms](../../tests/fft/GeneralFiles.lean) in `general.wasm` | `fastTransform(x)`, `fastInverse(x)` | Bluestein's algorithm for `1 ≤ n ≤ 2^27` complex points |
| `general.wasm` | `fastMixed(x, a, b)`, `inverseMixed(x, a, b)` | `n = a b` in the same range, `a > 0`, `b` a power of two |

The [plan](../../Library/Numerics/Fourier/Fft/Plan.lean) has `2n` words.  The first half holds the bit-reversal permutation.  The second holds real and imaginary components of twiddle factors.  The proof requires the exact result of `prepare(n)`.  The transform checks the plan length and trusts its contents.  The [session theorem](../../tests/TestSupport/FftExtended/Session.lean) covers one constructor call and a list of inputs of this length in either direction.  Each step preserves ownership and the contents of the plan.

For example, `make fft-extended-inputs` writes a 4,096-point complex input with zero imaginary parts.  The Wasmtime host accepts files of little-endian 64-bit words.  These commands use one plan for the forward and inverse calls.

```sh
build/tools/leanexe-wasmtime-host call build/fft/plans.wasm prepare \
  file-u64:build/fft/p.bin i64:4096
build/tools/leanexe-wasmtime-host call build/fft/plans.wasm planned \
  file-u64:build/fft/y.bin file-u64:build/fft/p.bin file-u64:build/fft/extended/padded-4096.bin
build/tools/leanexe-wasmtime-host call build/fft/plans.wasm unPlanned \
  file-u64:build/fft/z.bin file-u64:build/fft/p.bin file-u64:build/fft/y.bin
```

`real.wasm` stores bins zero through Nyquist.  Real DC and Nyquist bins give the inverse of the Hermitian extension.  [The inverse proof](../../Library/Numerics/Fourier/Fft/RestoreSound.lean) also defines the result for complex endpoints.  In `rectangle.wasm` the arguments are exponents.  In `general.wasm` the mixed-radix arguments are factors.  The [mixed implementation](../../Library/Numerics/Fourier/Fft/MixedProgram.lean) combines length-`b` transforms using a direct sum of `a` terms per output.  Bluestein uses a convolution of length `N`, the least power of two at least `2n − 1`.

## File proofs

[The checker](../../tests/fft/modules.py) compiles each source with the standard emitter and optimizer.  Lean proves validity, decoding, and equivalence for the exact bytes.  [The statement audit](../../tests/fft/ExtendedAudit.lean) checks the source and O3 recipe, reads the bytes again, and compares the execution and numerical theorems with instances of the general results.  The checker replays the declarations in the kernel and audits transitive axiom use.  Each group has a JSON report with its file digest and checking times.

The limits below count bytes from address zero.  The batch theorem requires `4288 + c × cost ≤ 65536 × 65535`, where `c` includes the warm-up.  Each call loads its arguments anew.  The proof bounds heap growth even if the allocator reuses no blocks.  Available memory can therefore restrict the shape or batch size further.

| Call | Cost per placement and call in bytes |
| --- | ---: |
| [Plan construction, grouped, or planned](../../tests/TestSupport/FftExtended/Budget.lean) | `80n + 280` |
| [Real forward](../../tests/TestSupport/FftExtended/RealBudget.lean) | `72n + 296` |
| Real inverse | `88n + 352` |
| [Rectangular forward or inverse](../../tests/TestSupport/FftExtended/AxesBudget.lean) | `80 × 2^(a+b) + 40(2^a + 2^b) + 616` |
| [Bluestein](../../tests/TestSupport/FftExtended/GeneralBounds.lean) | `184N + 32n + 840` |
| Mixed radix | `80n + 40b + 448` |

Retaining the plan in the instance gives the limit `4288 + 16n + 56 + c(64n + 224)` for construction and `c` transforms.  The two directions use the same plan.  The [ownership proof](../../tests/TestSupport/FftExtended/Hold.lean) keeps it separate from each result.

For finite inputs let `S` sum the magnitudes of the complex points or the absolute values of the real samples.  The following conditions suffice for acceptance and a round-trip error bound.  The file theorems cover separate batches with the forward result as the inverse input.

| File | Sufficient condition | Error measure |
| --- | --- | --- |
| [Plans](../../tests/TestSupport/FftExtended/Accuracy.lean) | Both arrays pass `massOk` | Complex modulus at each point |
| [Real](../../tests/TestSupport/FftExtended/RealAccuracy.lean) | `n S ≤ 2^995` | Euclidean norm for each consecutive pair of samples |
| [Rectangle](../../tests/TestSupport/FftExtended/AxesProof.lean) | `2^(a+b) S ≤ 2^993` | Complex modulus at each row and column |
| [General](../../tests/TestSupport/FftExtended/GeneralAccuracy.lean) | `n S ≤ 2^968` | Complex modulus at each point |

## Execution tests

[The test](../../tests/fft/extended.py) encloses the direct forward and inverse sums using [rational trigonometric intervals](../../tests/fft/check.py).  It checks each output against the appropriate numerical bound and each round trip against the original input.  Tests include subnormals, signed zeros, large exponents, malformed shapes, and nonfinite inputs.  The plan test compares results bit for bit across grouped execution, a plan passed as an argument, and a retained plan used on ten successive inputs.

| Method | Forward bins | Inverse points | Round-trip points or sample pairs | Upper bound on the largest error-to-bound ratio |
| --- | ---: | ---: | ---: | ---: |
| Plans | 5,110 | 5,110 | 5,110 | 0.08839 |
| Real | 2,895 | 5,608 | 2,805 | 0.05953 |
| Rectangle | 28,170 | 28,170 | 28,170 | 0.06612 |
| Bluestein | 21,011 | 21,011 | 19,519 | 0.01389 |
| Mixed radix | 47,641 | 47,641 | 43,498 | 0.09472 |

`make -j4 fft-extended-bench FFT_CPU=2` measures the four files and the standard O3 file on one Linux CPU.  [Lean generates the expected arrays](../../tests/fft/ExtendedInputs.lean).  [The driver](../../tests/fft/time_extended.py) checks each final result, runs every order equally often in 24 batches, and records the times, allocation counts, and peak process memory in `build/fft/extended-2.json`.  The call timer excludes input placement.  The separate session measurement includes process startup, instance creation, placement of every input, all calls, and writing the last result.
