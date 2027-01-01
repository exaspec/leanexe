# GPU transpose for rectangular FFTs

The [rectangular transform](../../Library/Numerics/Fourier/Fft/README.md#rectangular-transforms) transposes the array between its row and column passes and again after the second pass.  The two GPU kernels implement one transpose.  They move each binary64 component as a 64-bit word, preserving all bits.  The [Wasm FFT modules](fft-extended.md) compute their transposes and butterflies on the CPU.  A separate [binary64 PTX kernel](fft-ptx.md) computes the butterfly stages of a one-dimensional forward transform.

On a [checked build](../verified-manual.md#the-full-check), `make fft-transpose-files` emits and checks `build/fft/move.wgsl` and `build/fft/move.ptx` without a GPU.

| Command | Execution |
| --- | --- |
| `make fft-transpose FFT_DEVICE=wgsl` | WebGPU through wgpu-native |
| `make fft-transpose FFT_DEVICE=ptx` | CUDA driver compilation of PTX and a cubin from the same PTX, assembled by `ptxas` |
| `make fft-transpose` | Both tests |
| `make fft-transpose-bench` | Both tests and timings, with the same choice of `FFT_DEVICE` |

CUDA needs an NVIDIA GPU and the toolkit in `CUDA_HOME`, which defaults to `/usr/local/cuda`.  The WebGPU host accepts a software Vulkan driver.  On the GB10 the test selected the NVIDIA driver with `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nvidia_icd.json`.

## Proof

For height `h = 2^a` with `a ≤ 28`, width `w`, and `2 h w < 2^29` words in row-major order, [the index theorem](../../tests/TestSupport/FftDevice/Kernels.lean) gives the following equality for each row `i`, column `j`, and real or imaginary component `e`.

```text
output[2 (h j + i) + e] = input[2 (w i + j) + e]
```

The four input buffers hold `h`, `w`, the scale `2^(28−a)`, and the array.  A fifth buffer holds the output.  Both arrays start with a 64-bit word count that excludes the count itself.  The host supplies distinct buffers.  The test launches `⌈2 h w / 64⌉` groups of 64 invocations.  The WGSL back end requires a constant power-of-two divisor.  For a complex output index `q`, multiplying by the scale and dividing by `2^28` gives `⌊q/h⌋` without word overflow.  Both kernels use that calculation.

[The file theorems](../../tests/fft/TransposeFiles.lean) identify the UTF-8 bytes, parse them with the project's parsers, and apply [the execution proofs](../../tests/TestSupport/FftDevice/Execution.lean).  Each model admits a consistent execution.  Every consistent execution has no data race and gives the specified output, including the count.  [The specification](../../tests/TestSupport/FftDevice/File.lean) also equates the output on the bits of a Lean float array to the bits of `Rectangle.transpose`.  The proof covers the WGSL and PTX files.  Translation to GPU instructions, queue behavior, and device execution depend on the [WebGPU](../trusted-base.md#wgsl-wgsl-kernels) and [CUDA](../trusted-base.md#ptx-ptx-kernels) assumptions.

## Execution

[The test](../../tests/fft/transpose.py) builds an independent reference by copying the 16 bytes of each complex pair into a strided column.  The inputs include signed zeros, subnormals, infinities, NaNs with distinct payloads, and arbitrary bit patterns.  The test checks both the output and the preserved input.  The same 14 shapes, totaling 259,820 data words, passed on llvmpipe, SwiftShader, and all three GB10 paths.  The timing run adds four shapes, bringing the total to 2,627,308 words per path.

The single-launch columns give milliseconds to supply the arguments, load the input from a file, initialize the output, launch, and write the result to a file.  The batch columns give microseconds per launch for 64 launches with resident inputs and one synchronized readback to a file.  They include command submission and one sixty-fourth of the readback time.  The host checks the returned bytes after stopping the timer.

| Rows × columns | WGSL ms | PTX ms | Cubin ms | WGSL µs | PTX µs | Cubin µs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 × 64 | 0.806 | 0.372 | 0.370 | 27.06 | 7.55 | 6.98 |
| 64 × 1,024 | 1.819 | 1.005 | 0.672 | 30.32 | 19.53 | 12.22 |
| 256 × 256 | 1.474 | 0.816 | 0.955 | 27.61 | 16.40 | 19.06 |
| 1,024 × 64 | 1.837 | 1.011 | 0.668 | 30.30 | 19.26 | 11.98 |
| 1,024 × 1,024 | 16.576 | 14.883 | 14.750 | 293.39 | 312.13 | 321.19 |

For each timed shape the driver checks a warm-up, then measures the three paths in all six orders and repeats those orders in reverse.  The table gives the medians of the twelve rounds.  Both tests initialize the output before the first launch.  The batch test checks the final contents after the 64 launches.  Each launch reads the same input and overwrites the same output.

For a 64 × 64 matrix the fastest median for one transpose with transfers was 370 µs.  At that rate two separate transposes would take 740 µs before any butterflies.  On the same machine a [complete 64 × 64 transform](fft-extended.md#execution-time-and-memory) with the grouped O3 Wasm program took 490 µs on one X925 core with its input already in linear memory.  A GPU implementation of the full transform would also need binary64 butterflies and synchronization between stages.

Starting a host process and loading the kernel took 288 ms for WGSL, 250 ms for PTX, and 195 ms for the cubin in this run.  Assembling the cubin took another 23 ms.  The table excludes those one-time costs.

[The full table](fft-transpose.csv) includes a separate measurement of readback alone.  [The observations](fft-transpose.json.gz) include the host and driver configurations, startup and assembly times, file hashes, and every timed round at [6b7ef3653](https://github.com/exaspec/leanexe/tree/6b7ef365379dedcbd0f3bf2628ded5b41ae4bd67).
