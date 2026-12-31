# FFT performance

`make fft-bench FFT_CPU=2` on a checked Linux build compares the [binary64 forward and inverse transforms](../../Library/Numerics/Fourier/Fft/README.md) in Wasmtime.  Omitting `FFT_CPU` selects the first available CPU.  The test runs on one logical CPU and needs that CPU and its sibling idle.  `make fft-files` runs the proof and input steps alone.

## Workload

[The generator](../../tests/fft/Inputs.lean) writes the interleaved binary64 words of one complex signal per length, with seed 945076.  Both directions read the same signal.  The forward transform uses a negative exponent.  The inverse uses a positive exponent and divides by the length.

| Complex values | Timed calls per batch | Maximum heap top in bytes, including warm-up |
|---:|---:|---:|
| 64 | 1,024 | 5,014,488 |
| 256 | 256 | 4,813,272 |
| 1,024 | 128 | 9,551,320 |
| 4,096 | 32 | 9,745,624 |
| 16,384 | 8 | 10,623,640 |
| 65,536 | 4 | 23,598,648 |

[The driver](../../tests/fft/time_fft.py) precompiles the canonical, O3, and runtime files.  It runs each ordering of the three files, then repeats the six orderings in reverse.  Each batch runs in a fresh process.  The host places the input before each call and times the call alone.  The interval includes the magnitude test, the phase table, bit reversal, all butterfly stages, and result allocation.  An inverse call also conjugates the input, conjugates the result, and scales it.  The driver compares the final result of every batch with Lean word for word.  A separate single-call test compares the results and the allocator counters of all three files.

`build/fft/times-CPU.json` records file and input digests, the proof times, the host and CPU, initialization time, the sum of the call times per batch, whole-process time, peak resident memory, minor faults, and involuntary context switches.  The reported call time is the median batch total divided by the timed call count.  Process memory includes Wasmtime.  The heap bound concerns the Wasm allocator.

## Proof

[The file proofs](../../tests/fft/Files.lean) check decoding, the selected optimization recipe, validity, and the results of all calls on each file.  [The checker](../../tests/fft/files.py) replays the declarations with Lean's kernel and audits the axioms of the declarations and their imports.  The driver checks the digests before and after measurement.

[The batch proof](../../tests/TestSupport/FftTiming.lean) composes the file theorem with the allocation and call proofs.  It preserves the trigonometric tables across calls.  For any input of `2 n` floats, `n = 2^m`, `m ≤ 28`, the heap starts at 4,288 bytes and grows by at most `72 n + 280` bytes per call including input placement.  The proof requires the sum to fit within 65,535 Wasm pages.  Each call returns the specified Lean result, including rejection.  The proof covers the warm-up and every timed call.  The host, timer, and Wasmtime execution engine remain outside the theorem.
