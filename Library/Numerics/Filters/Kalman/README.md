# A scalar Kalman filter for a temperature sensor

A temperature probe reports an unsigned number of tenths of a degree. The first reading is
202 (20.2 °C), and the prior estimate is 200 (20.0 °C). How much should the reading move the
estimate? The filter gives more weight to measurements when the predicted variance is high.

## Run the example

From the repository root, with the pinned Lean toolchain and dependencies available, run

```sh
lake -R build Library.Numerics.Filters.Kalman.Program Library.Numerics.Filters.Kalman.Controller
lake env lean --run Library/Numerics/Filters/Kalman/Main.lean
```

[Main.lean](Main.lean) uses an eight-reading trace. These are the first and last rows of a
native Lean run. The estimate and variance columns show the lower mean endpoint and upper
variance endpoint rounded for display. Use `--bits` for both endpoints as binary64 words.

| Reading | Estimate | Variance | Integer controller |
|---:|---:|---:|---:|
| 202 | 201.111111 | 2.222222 | 201 |
| 201 | 201.061538 | 1.784615 | 201 |
| 199 | 200.215420 | 1.641723 | 200 |
| 208 | 206.286998 | 1.562110 | 206 |

The final estimate is about 20.629 °C. Variance is in squared ticks. The numerical interval
around the estimate describes rounding uncertainty. It says nothing by itself about how
close the temperature is to the estimate.

## Use the filter in a program

```lean
import Library.Numerics.Filters.Kalman.Program
open Library.Numerics.Filters.Kalman

def estimate (samples : Array Float) : State :=
  run 200.0 4.0 1.0 4.0 samples
```

For a stream, retain the result of `start 200.0 4.0` and feed one sample at a time to
`step state 1.0 4.0 reading`. Only consume a result with `status == 0`. A negative prior or
process variance, nonpositive measurement variance or nonfinite input gives 1. Rejected
arithmetic gives 2. A failed state persists. An empty block checks the prior alone. The
streaming interface assumes the state came from `start` or a previous step.

The model is a random walk observed directly. Starting at variance 4, the process adds
one squared tick between samples. The measurement variance is 4. Thus the first predicted
variance is 5, the gain is 5/9, and the first posterior variance is 20/9.

For predicted variance p and measurement variance r, [Program.lean](Program.lean) uses
`k = p/(p+r)`, the weighted sum `r/(p+r) * x + k * z`, and variance `k * r`.
This avoids the dependency introduced by subtracting two quantities that both contain p.
The proof relates the weighted sum to the usual innovation update.

## Bounds on the filtered mean and variance

**If the block returns status zero, its two intervals contain the exact real mean and variance of the filter on the supplied binary64 inputs.** No separate sign assumptions are required of the caller. A successful empty block encloses the prior.

| Source | Mathematical statement |
|---|---|
| [Spec.lean](Spec.lean) | For p ≥ 0 and r > 0, the gain lies in [0,1), and the correction gives variance between 0 and p. The nonnegativity result iterates over lists. |
| [Spec.lean](Spec.lean) | `risk_gap` gives the excess quadratic risk of any linear gain a as (p+r)(a−k)². `gain_optimal` follows. Interpreting this risk as error variance requires uncorrelated errors with those variances. |
| [Proof.lean](Proof.lean) | `step_sound` and `run_sound` propagate enclosures through the executable step and array fold under the five explicit arithmetic laws. `steady` specializes the real recurrence to the controller. The cumulative controller error stays strictly below one tick for every finite trace starting at the same integer mean. |
| [Soundness.lean](Soundness.lean) | The five arithmetic laws hold for the library’s binary64 intervals. The input checks establish the hypotheses of each update. The theorem `accepted_contains` proves the block result above. |
| [Controller.lean](Controller.lean) | For all unsigned 64-bit inputs, `tick_error` bounds the result's distance from the exact average by half a tick, including at the word limits. |
| [UartProof.lean](UartProof.lean) | For an estimate in byte range, the four polling phases issue the specified requests, waiting repeats the correct status request, and the next estimate still fits in one byte. |

[Master.lean](Master.lean) proves the same enclosure for the compiled WebAssembly
`run` export. The caller needs the verified compiler's ready store, argument representation,
separation and memory premises. Under those premises the call returns without a trap.
A returned error status is still possible. There is no theorem that every finite trace
succeeds, that the interval stays narrow or that a particular sensor obeys the model.

## The integer controller and the two UARTs

The controller uses a different fixed tuning. With posterior variance 2, process variance 2
and measurement variance 4, the next gain is exactly one half and the next posterior variance
is again 2. `tick` moves halfway to the reading, rounding ties toward the old estimate.
[Uart.lean](Uart.lean) reads one byte, updates once, and returns one byte. Each window issues
one register request. The initial state is 51203, which packs estimate 200 and phase 3.

`make kalman-m7` targets the CMSDK UART0 of the QEMU mps2-an500 and USART3 on the
NUCLEO-F767ZI. It generates `build/kalman/cmsdk.bin` and
`build/kalman/usart3.bin`. A sender should wait for the reply before writing another byte.
The native register tests exercised both maps including busy states. Each map returned
267 correct replies, including a sweep through every byte value. The [UART check](../../../../tests/baremetal/uart_kalman.py)
uses the same inputs for the emulator and physical board. Run `make kalman-qemu` with
`qemu-system-arm` installed, or, after loading the USART3 image and resetting the board,
run `uv run tests/baremetal/uart_kalman.py --device /dev/ttyACM0` with the actual port.
The 4,886-byte CMSDK image passed all 267 exchanges on QEMU 10.0.13.
The 5,602-byte USART3 image was generated but has not been tested on a physical board.
The [compiled request functions](../../../../tests/TestSupport/M7/Kalman.lean) have
checked implementation theorems for both register maps.

[KalmanStep.lean](../../../../tests/TestSupport/M7/KalmanStep.lean) proves that a call
of the generated Thumb code returns the two specified words in at most **1,487 model
steps**, with a **328-byte stack bound** for either map. This assumes the generated
code is loaded, the call arguments and control registers are set up correctly, and the
theorem's memory and stack conditions hold. It covers one request at a time. Boot,
peripheral behavior and the number of polls before a byte arrives are outside that
bound. No hardware cycle count was measured.

## Reproduce the checks

```sh
lake -R build Library.Numerics.Filters.Kalman.Soundness Library.Numerics.Filters.Kalman.UartProof Demos.Navigation.Program
make kalman
```

The [verification notes](../../../../tests/kalman/README.md) describe the test design.
The [regressions](../../../../tests/kalman/Cases.lean) include a 10,000-sample run with
P₀ = Q = R = 1 and repeated measurement 2. Its variance interval stayed positive and ended
narrower than 10⁻¹³. The [oracle](../../../../tests/kalman/reference.py) compares all eight
updates above with exact fractions. The same target exercises the
[six-state tracker](../../../../Demos/Navigation/README.md). The separate `make kalman-wasm`
target checks compilation, emitted bytes and axioms. With Node installed, `make kalman-replay`
also compares the WebAssembly and native results bit for bit.
