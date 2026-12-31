# Optional FFT modules

After a checked `make build`, `make -j4 fft-extended` emits four O3 Wasm files into `build/fft/`, proves their execution and numerical bounds, and tests them in Wasmtime.  `make fft-extended-files` stops after checking the files.  The [standard FFT module](../../Library/Numerics/Fourier/Fft/README.md) keeps its four exports.  The [paired SIMD module](fft-simd.md) has a separate in-place interface.  The [private optimization trials](fft.md#optional-modules) checked another version of each O3 file against the same specifications.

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

The [Lean definitions](../../Library/Numerics/Fourier/Fft/Extended/Program.lean) use the same arguments.  For a valid interleaved input, `viaPlan` computes the length from the number of pairs.  `realPair` takes one float per sample.

```lean
import Library.Native

open Library.Numerics.Fourier.Fft.Extended

def viaPlan (xs : Array Float) : Array Float :=
  let p := prepare (UInt64.ofNat (xs.size / 2))
  unPlanned p (planned p xs)

def realPair (xs : Array Float) : Array Float :=
  inverseReal (real xs)
```

The [plan](../../Library/Numerics/Fourier/Fft/Plan.lean) has `2n` words.  The first half holds the bit-reversal permutation.  The second holds the real and imaginary components of `⌊n/2⌋` twiddle factors.  `prepare(1)` returns two zero words.  The proof requires the exact result of `prepare(n)`.  The transform checks the plan length and trusts its contents.  The [session theorem](../../tests/TestSupport/FftExtended/Session.lean) covers one constructor call and a list of inputs of this length in either direction.  Each step preserves ownership and the contents of the plan.

For example, `make fft-extended-inputs` writes a 4,096-point complex input with zero imaginary parts.  The Wasmtime host accepts files of little-endian 64-bit words.  This session passes the plan and the intermediate spectrum by address.

```sh
build/tools/leanexe-wasmtime-host session build/fft/plans.wasm <<'END'
arg-u64 4096
call prepare 1
keep 0 result:0
file-u64 1 build/fft/extended/padded-4096.bin
arg-ptr 0
arg-ptr 1
call planned 1
keep 2 result:0
arg-ptr 0
arg-ptr 2
call unPlanned 1
save-u64 result:0 build/fft/z.bin
stats
memory-size
done
END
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

The [two-call proof](../../tests/TestSupport/FftExtended/Direct.lean) starts with a borrowed input in a ready instance, or places the input in a fresh instance.  The inverse reads the forward result from the address returned by the first call.  Both calls receive the same dimensions.  [The three-call proof](../../tests/TestSupport/FftExtended/PlanRound.lean) starts with `prepare` and retains ownership of the plan through both calls.

The table gives sufficient conditions for finite inputs.  Let `S` sum the magnitudes of the complex points or the absolute values of the real samples.  For real data `n` denotes half the number of samples.  The matrix has `h = 2^a` rows, `w = 2^b` columns, and `n = hw` points.  Adding 4,288 bytes to the last column gives the fresh-instance bound including placement.  The total must fit within 65,535 pages.

| Direct round trip | Condition | Error measure | Bytes above 4,288 |
| --- | --- | --- | ---: |
| [Grouped](../../tests/TestSupport/FftExtended/Accuracy.lean) | `S ≤ 2^970` | Complex modulus at each point | `112n + 448` |
| [Retained plan](../../tests/TestSupport/FftExtended/PlanRound.lean) | `S ≤ 2^970` | Complex modulus at each point | `112n + 392` |
| [Real](../../tests/TestSupport/FftExtended/RealAccuracy.lean) | `n S ≤ 2^995` | Euclidean norm for each consecutive pair of samples | `144n + 576` |
| [Both rectangular paths](../../tests/TestSupport/FftExtended/AxesProof.lean) | `n S ≤ 2^993` | Complex modulus at each row and column | `144n + 80(h + w) + 1176` |
| [Bluestein](../../tests/TestSupport/FftExtended/GeneralAccuracy.lean) | `n S ≤ 2^968` | Complex modulus at each point | `368N + 48n + 1624` |
| [Mixed radix](../../tests/TestSupport/FftExtended/GeneralAccuracy.lean) | `n S ≤ 2^968` | Complex modulus at each point | `144n + 80b + 840` |

The separate batch proofs allow the host to reload the intermediate result.  For `planned` and `unPlanned`, the batch accuracy theorem requires that both inputs pass `massOk`.

## Execution tests

[The test](../../tests/fft/extended.py) encloses the direct forward and inverse sums using [rational trigonometric intervals](../../tests/fft/check.py).  It checks each output against the appropriate numerical bound and each round trip against the original input.  Tests include subnormals, signed zeros, large exponents, malformed shapes, and nonfinite inputs.  The plan test compares results bit for bit across grouped execution, a plan passed as an argument, and a retained plan used on ten successive inputs.

Across 2,107 direct round trips, the two result arrays agreed bit for bit with separate calls that reload the spectrum.  Each session also met the allocation, release, and page checks.  The direct counts were 90 per plan path, 88 for real signals, 390 per rectangular path, 439 for Bluestein, and 620 for mixed radix.

| Method | Forward bins | Inverse points | Round-trip points or sample pairs | Upper bound on the largest error-to-bound ratio |
| --- | ---: | ---: | ---: | ---: |
| Plans | 5,110 | 5,110 | 5,110 | 0.08839 |
| Real | 2,895 | 5,608 | 2,805 | 0.05953 |
| Rectangle | 28,170 | 28,170 | 28,170 | 0.06612 |
| Bluestein | 21,011 | 21,011 | 19,519 | 0.01389 |
| Mixed radix | 47,641 | 47,641 | 43,498 | 0.09472 |

`make -j4 fft-extended-bench FFT_CPU=2` measures the four files and the standard O3 file on one Linux CPU.  [Lean generates the expected arrays](../../tests/fft/ExtendedInputs.lean).  [The driver](../../tests/fft/time_extended.py) checks each final result, runs every order equally often in 24 batches, and records the times, allocation counts, and peak process memory in `build/fft/extended-2.json`.  The call timer excludes input placement.  The separate session measurement includes process startup, instance creation, placement of every input, all calls, and writing the last result.

## Execution time and memory

[The medians and ranges](fft-extended.csv) cover 70 groups of calls and eight sessions per CPU.  [The compressed JSON](fft-extended.json.gz) records every batch, file digest, and input digest.  Each CPU ran the same Wasm files and inputs under Wasmtime 44.  The first table gives median microseconds per forward call.  All files use O3.  The standard transform and `grouped` compute their own twiddle factors.  `planned` uses a previously computed table.

| Input and export | Ryzen 3 PRO 7330U | Cortex-X925 | Cortex-A725 |
| --- | ---: | ---: | ---: |
| 4,096 complex points, `fft` | 822.4 | 746.7 | 1,784.0 |
| 4,096 complex points, `grouped` | 477.0 | 508.1 | 1,457.5 |
| Plan for 4,096 points, `prepare` | 128.5 | 154.4 | 406.8 |
| 4,096 complex points, `planned` | 413.1 | 479.9 | 1,547.9 |
| 4,096 real samples, `real` | 351.2 | 425.5 | 1,185.3 |
| 64 × 64 complex points, `rectangle` | 824.7 | 720.2 | 1,670.6 |
| 64 × 64 complex points, `rowsCols` | 493.4 | 490.2 | 1,289.6 |

For the real input, `real` returned 2,049 bins.  Running `grouped` on 4,096 complex values with zero imaginary parts took 476.0, 507.5, and 1,456.6 µs and returned all 4,096 bins.  Both rectangular implementations returned identical bits and allocated 11 blocks per call including placement.

The second table gives median milliseconds for a process that transforms the same 4,096-point input 33 times.  Reloading reads the plan from a file before each call.  Retaining the plan includes one `prepare` call inside Wasm.

| CPU | Standard | Grouped | Reloaded plan | Retained plan |
| --- | ---: | ---: | ---: | ---: |
| Ryzen 3 PRO 7330U | 30.04 | 18.55 | 17.69 | 16.58 |
| Cortex-X925 | 26.07 | 18.18 | 17.86 | 17.41 |
| Cortex-A725 | 61.99 | 51.16 | 55.21 | 54.53 |

Compared with reloading, retaining the plan reduced allocations from 132 to 100 and final linear memory from 101 to 69 pages on all three CPUs.  Each plan session released 33 blocks.  The grouped session used 68 pages and released 66 of 132 blocks.  On the A725, recomputing the factors in `grouped` was faster than using a plan, even with the plan in memory.

The mixed-radix sum costs `a` terms per output.  For `a × b = 3 × 1,024`, `fastMixed` took 595, 670, and 1,706 µs, compared with 3,414, 3,911, and 11,067 µs for `fastTransform`.  At `63 × 64`, Bluestein took less time on Ryzen and X925.  On A725 the order changed between `63 × 64` and `127 × 32`.  For the prime length 4,093 with `b = 1`, the direct sum took 222, 273, and 477 ms.  Bluestein took 3.43, 3.93, and 11.11 ms.  The files leave the choice to the caller.
