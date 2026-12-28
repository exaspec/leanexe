# Alignment checks in AArch64 code

On the Cortex-X925, omitting the alignment test reduced mean execution time by 21.58% for insertion sort, 22.45% for the linear layer, and 19.62% for layer normalization.  On the Cortex-A725 the reductions were 17.81%, 18.88%, and 17.42%.  On both cores Wasmtime ran insertion sort faster than either CompCert translation.  The aligned translation ran the two neural network kernels faster than Wasmtime.

The [Clight translation](../../LeanExe/Native/Translate.lean) normally tests the alignment of each 64-bit load or store after checking the memory bound.  If the address is not a multiple of eight, the translation accesses eight bytes separately.  When the caller supplies [aligned inputs](../../LeanExe/Pipeline/ImplementsAligned.lean), the [aligned translation](../../LeanExe/Native/Proof/AlignedNative.lean) keeps the bounds check and uses one word access.  With sufficient interpreter fuel, the proof establishes alignment for each in-bounds 64-bit access.  It also establishes alignment of the heap and the result blocks on normal return.

## Time per call

The native columns give mean milliseconds over 16 placements of each object.  The change is `100 × (aligned / normal − 1)`.  The Wasmtime column gives the median of 44 batches per input and core paired with unpadded native code.  All three use the canonical Wasm module.  The [runtime profile](runtime.md) and the [handwritten C and Rust references](references.md) have separate measurements.

| CPU | Input | Normal ms | Aligned ms | Change | Wasmtime ms |
|---|---|---:|---:|---:|---:|
| X925 | SHA-256 | 12.906 | 12.808 | −0.76% | 11.501 |
| X925 | SHA3-256 | 9.888 | 9.854 | −0.34% | 10.899 |
| X925 | CRC-32 | 3.823 | 3.768 | −1.43% | 2.727 |
| X925 | Insertion sort | 23.697 | 18.582 | −21.58% | 6.159 |
| X925 | Euler | 180.291 | 177.229 | −1.70% | 139.242 |
| X925 | Linear | 2.313 | 1.793 | −22.45% | 2.662 |
| X925 | Layer normalization | 3.571 | 2.870 | −19.62% | 5.161 |
| A725 | SHA-256 | 30.023 | 29.957 | −0.22% | 22.352 |
| A725 | SHA3-256 | 21.239 | 21.156 | −0.39% | 19.567 |
| A725 | CRC-32 | 6.279 | 5.340 | −14.95% | 3.827 |
| A725 | Insertion sort | 38.172 | 31.372 | −17.81% | 12.285 |
| A725 | Euler | 419.803 | 412.548 | −1.73% | 277.746 |
| A725 | Linear | 4.626 | 3.753 | −18.88% | 4.264 |
| A725 | Layer normalization | 6.392 | 5.279 | −17.42% | 8.917 |

SHA-256, SHA3-256, and CRC-32 use the same 1 MiB input.  Insertion sort uses 4,096 words, Euler calls `solve 32`, the linear layer uses a 768 × 768 matrix, and layer normalization uses a row of 768 elements.  The [canonical Wasm instruction counts](counts.md#operations-per-call) give 25,084,468 word loads and stores for insertion sort, 2,361,601 for the linear layer, and 3,544,321 for layer normalization.  These counts exclude allocator bodies.

Across the 16 placements of insertion sort on the X925, the normal translation took 20.251 to 28.342 ms and the aligned translation took 16.364 to 21.189 ms.  Each time is the mean of four batches at one address.  Averaged over placements, the savings were 21.46% in the first trial and 21.71% in the second.

## Proofs and measurements

At [d85b87358](https://github.com/exaspec/leanexe/tree/d85b873584f340167cd8bdbf500fb7ea055d53a5) Lean checked the native proofs and LeanChecker replayed the Lean modules.  The [driver](../../tests/TestSupport/Native/Verified.lean) requires a proof for each translated export in aligned mode and compares the translation with the Clight program from `clightgen`.  The proofs concern Lean’s Clight model.  Both translations require the host to meet the argument representation and separation conditions.  The aligned translation also assumes an aligned heap and argument blocks.

The [trusted base](../native-translator.md#trusted-base-of-the-native-path) includes the Clight correspondence, CompCert’s proof, its assembly printer, the assembler, and the linker.  The measured compiler used [CompCert 494c597](https://github.com/AbsInt/CompCert/tree/494c59743d5ed88a9f4841d5b2d022f9e09dedfd) with the [upstream stack alignment correction](../../Demos/ATC/review.md#aarch64-stack-alignment).

For each translation, the C files, Clight dumps, and six CompCert objects matched those from the full check.  The 133 global symbols of translated functions and initializers had the expected sizes and addresses after linking.  For each module, translation, and offset, all four executables agreed byte for byte except for two temporary object names.  Local `STT_FILE` symbols refer to these names in the ELF string table outside the loadable segments.

After `make build` on the NVIDIA GB10, `make native-placements BENCH_CORE=8` selected the Cortex-X925.  `BENCH_CORE=3` selected the Cortex-A725.  The [benchmark](../../tests/native/bench.py) ran twice per core with CompCert 3.18 and Wasmtime 44.0.0.  Each translation ran at offsets 0 to 60 bytes in steps of four, in increasing and decreasing order.  This gives 64 native batches per workload, translation, and core.  Each workload also ran in eleven native and Wasmtime pairs per trial and translation, reversing the order after each pair.

The [native](../../hosts/native-bench.c) and [Wasmtime](../../hosts/wasmtime-host.c) hosts place the arguments before each call, make one warm-up call, and time the remaining calls.  Each batch ends after one second or 100 timed calls, whichever comes first, with a limit of 30 for linear.  The 3,024 accepted batches included 178,921 timed calls.  Each batch returned the expected result on its last call.  The driver repeated six pairs that failed its idle check.  The check requires a one-minute load average below one and no `lean` or `lake` process.

The [records](placements.json.gz) contain the four runs in the table under `trials` and two earlier runs under `pilots`.  The pilots used the same objects and function addresses.  The benchmark overwrote three of the four sets of pilot executables before the segment comparisons.

The archive gives the environments, call counts, time totals, input and output hashes, and the object and executable comparisons.  Each pair of integers in `batches` and `sweeps` gives the number of timed calls and their total nanoseconds.  The [placement method](../native-translator.md#benchmark-method) describes the links and the role of code addresses.
