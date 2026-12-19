# Reproducing the Kalman examples

Start with the [temperature sensor](../../Library/Numerics/Filters/Kalman/README.md)
and the [relative navigation tracker](../../Demos/Navigation/README.md) for the programs,
their printed output and the scope of each theorem. To run the two traces and all their native
regressions from the repository root, use

```sh
lake -R build Library.Numerics.Filters.Kalman.Soundness Library.Numerics.Filters.Kalman.UartProof Demos.Navigation.Trace
make kalman
make axioms-modules AUDIT_MODULES="Library.Numerics.Filters.Kalman.Soundness Library.Numerics.Filters.Kalman.UartProof Demos.Navigation.Trace"
```

The test uses Lean and uv with Python 3.12 or newer. It writes decimal **bit patterns** for
binary64 values under `build/kalman`. Printing floating-point numbers rounded to six decimals
would hide almost all the enclosure information.

| Trace | Independent check |
|---|---|
| `scalar.txt` | [reference.py](reference.py) computes the innovation update with rational numbers and checks both endpoints after each reading. The Lean driver also compares the block and streaming APIs. |
| `uart.txt` | [Cases.lean](Cases.lean) checks every register request including the two waiting phases. [uart_kalman.py](../baremetal/uart_kalman.py) checks the replies by rounding the sum in the appropriate direction. |
| `navigation.txt` | The reference reconstructs the motion, solves for the gain by Gauss–Jordan inversion, and applies Joseph's formula. It checks all six coordinate intervals, the decisions, the distances when a fix is present, and positive pivots in both differences between the augmented matrices. |

The 65-digit reference starts from the exact values of the binary64 inputs.
Taylor series evaluate sine and cosine for the two small angles in this trace.
Its finite precision makes these checks numerical evidence. A failure to establish a
strictly positive pivot in either difference would fail the test even for an exact
semidefinite bound with a zero pivot.

The existing [Gate reference](../gate/gate.py) also passed 325 cases after the shared
elimination step moved into the library. Its coverage includes singular and asymmetric
covariances, dimensions through 64 and thresholds on interval endpoints.

## Proof notes

For the scalar program, using the same uncertain variance twice in a subtraction can
enlarge the range at every step. Computing the posterior as gain times measurement
variance and using two weights for the mean avoided that problem in the long run.
The [interval guidance](../../VKB/entries/interval-enclosures/README.md) suggested
carrying implications from accepted status through the operations. The
[array fold method](../../VKB/entries/array-fold-list-induction/README.md) then
worked with a generalized invariant over the current estimate. The integer proof
uses the half-tick local error and the factor of one half on the previous error.

For navigation, a separate interval for each matrix entry loses correlations on
successive predictions. The augmented matrix keeps a common order for the mean,
covariance and accumulated distance. Comparing the risks at a common gain allowed
the measurement shift to cancel. The [Schur comparison](../../VKB/entries/schur-order/README.md)
records the argument. The [block proof](../../Demos/Navigation/Block.lean)
establishes the inverse formula without expanding a three-by-three inverse. A row minus
the gain-weighted measurement rows stays fixed because its first three entries are
zero. After the pivots the measurement rows themselves vanish. This identifies the
remaining block with the same row combination on the original joint matrix.

The executable proof uses the [loop invariant](../../Demos/Gate/EliminationProof.lean)
for the partial elimination. Three scalar pivot comparisons propagate the order of the
joint matrices. Mirroring one triangle before summing the row radii ensures that the
error matrix used to justify padding is symmetric. The distance follows by subtracting
the old and new accumulator bounds in opposite endpoint order. This allowed the
[trace proof](../../Demos/Navigation/Trace.lean) to derive agreement on gate decisions
at each step and then induct over the remaining frames.

Splitting the interval radius and trigonometric lemmas into small imports kept the
numerical proof independent of the compiler and the logarithm proof. In the HCW
coefficient table a sequence of tactic splits repeatedly simplified all later cases.
A single lemma transporting an enclosure through a shared condition allowed one
proof per entry without that expansion.

## Compiled programs

| Command | Checked result |
|---|---|
| `make kalman-wasm` | [Emit.lean](Emit.lean) writes the 4,884-byte `libkalman.wasm` and 26,547-byte `navigation.wasm`. [Files.lean](Files.lean) proves that the bytes are the verified encodings and decode to the compiled modules. |
| `make kalman-replay` | With Node installed, [replay.mjs](replay.mjs) compares the exported functions with the native traces. All eight scalar prefixes and 1,000 navigation steps matched bit for bit, including both matrices, all six mean intervals and the gate report. |
| `make kalman-m7` | [Images.lean](Images.lean) emits the CMSDK and USART3 images. [KalmanStep.lean](../TestSupport/M7/KalmanStep.lean) proves that either generated request function returns the specified pair of words under the call assumptions. |
| `make kalman-qemu` | The CMSDK image ran on the QEMU mps2-an500. All 267 byte exchanges passed. The Nucleo board image has not been run on hardware. |

A WebAssembly host allocates each array as a length word followed by binary64
values in little-endian order. The scalar `run` borrows its sample array. In navigation,
`initial` consumes the prior array and `navigate` consumes the previous track. The host
releases the borrowed impulse and observation arrays after each call and reuses the
noise matrix. The host can read all six coordinates from the same track because
`coordinate` only borrows it. Releasing a moved array again caused a trap in the
first host test. Following the generated ownership modes fixed the replay.

## Axiom checks

The focused walk starting at `Demos.Navigation.Trace`, `Demos.Gate.GateSoundness`
and `Library.Numerics.Filters.Kalman.UartProof` checked 4,281 repository declarations.
The walk starting at both compiled filter masters and `TestSupport.M7.KalmanStep`
checked 42,574 repository declarations. Both walks reached only `propext`,
`Classical.choice` and `Quot.sound`. Their imports overlap. These counts describe
the checked build of this branch and can change as the dependencies evolve.

To repeat the compiled walk after the builds above, run

```sh
make axioms-modules AUDIT_MODULES="Demos.Navigation.Master Library.Numerics.Filters.Kalman.Master TestSupport.M7.KalmanStep"
```
