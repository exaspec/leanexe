# Relative navigation from position fixes

A deputy spacecraft sends a three-coordinate position fix relative to a chief in a circular
orbit. The tracker uses the motion model to estimate the velocities that the instrument
cannot measure. It can coast without a fix, account for a known impulse and discard a
large innovation. The example uses synthetic measurements.

## Run a flight segment

Run these commands from the repository root.

```sh
lake -R build Demos.Navigation.Program
lake env lean --run Demos/Navigation/Main.lean
```

[Main.lean](Main.lean) starts 80 m along track with zero relative velocity. The initial
position and velocity standard deviations are 10 m and 0.1 m/s per axis. Each coast lasts
10 s except for every eleventh coast, which lasts 5 s. The mean motion is 0.0011 rad/s.
At the end of coast 8 the deputy receives a known 0.01 m/s along-track impulse. The table
shows selected lines from the Lean run, rounded to six decimal places.

| Step | Seconds | Decision | Radial m | Along-track m | Cross-track m |
|---:|---:|---|---:|---:|---:|
| 1 | 10 | Update | −0.478712 | 79.764076 | 0.001123 |
| 4 | 10 | Coast | −0.112325 | 80.154274 | −0.177428 |
| 6 | 10 | Reject fix | 0.503566 | 79.654401 | 0.292476 |
| 8 | 10 | Update | −0.364390 | 80.041790 | 0.305476 |
| 11 | 5 | Update | −0.083476 | 80.043745 | 0.136239 |
| 12 | 10 | Update | 0.095351 | 80.087975 | −0.034319 |

At step 4 no observation arrives. At step 6 the measured radial offset jumps to 40 m.
Both branches keep the prediction and advance time. The rejection also reports a distance
above the threshold. Neither branch resets the velocity estimate.

## Call the tracker

```lean
import Demos.Navigation.Program
open Demos.Navigation

def firstFix : Track :=
  let prior := initial #[0.0, 80.0, 0.0, 0.0, 0.0, 0.0] 100.0 0.01
  let noise := #[4.0, 1.0, 0.0, 1.0, 4.0, 0.5, 0.0, 0.5, 4.0]
  navigate prior 0.0011 10.0 0.000001 #[0.0, 0.0, 0.0] noise #[-0.5, 79.75, 0.0] 16.0
```

Use only a track from `initial` or a successful step. Save the last good track until the
next step succeeds. `navigate` takes the prior, mean motion, elapsed time, velocity-kick
variance per step, known three-axis velocity increment, row-major 3 × 3 observation
covariance, position or `#[]`, and squared-distance threshold. The known impulse and
independent velocity noise apply **after** the coast and **before** the observation. Split
a coast at any earlier burn. The variance parameter is per step, so the caller supplies a
different value if it depends on elapsed time. The example uses a constant value.

For a known schedule, cache `transition rate dt` and pass the resulting matrix to
`advance`, as the driver does. The order of the six coordinates is x, y, z, vx, vy, vz
in the local orbital frame of [PassiveSafety](../PassiveSafety/README.md). Use
`coordinate track i` for each mean interval and check its status. Diagonal entries
`lower[8*i]` and `upper[8*i]` bound a variance. Off-diagonal entries cannot be read
as componentwise bounds.

| Status | Verdict | Action |
|---:|---:|---|
| 0 | 0 | Use the prediction. There was no fix and the distance field is a placeholder. |
| 0 | 1 | Use the corrected track. The distance upper bound is at most the threshold. |
| 0 | 2 | Use the prediction. The distance lower bound exceeds the threshold. |
| 1 | 0 | Check dimensions, finite inputs, time, variances and observation covariance. |
| 2 | 0 | Arithmetic or an innovation pivot failed. No new estimate is available. |
| 3 | 0 | The interval straddles the threshold. Resolve the ambiguity before advancing. |

An invalid or numerically inconclusive observation covariance fails the input check.
A retry must start from the previous good track. The value 16 is a tuning choice for this demonstration. A decision at this threshold
does not establish an empirical miss rate.

## How the update works

[Program.lean](Program.lean) uses the coefficients of the
[Hill–Clohessy–Wiltshire solution](../PassiveSafety/Model.lean) with the library's
interval sine and cosine. With predicted covariance P, predicted mean x, position
selector H, observation z and measurement covariance R, form

```math
C = PH^T, \quad S = HC + R, \quad
A = \begin{pmatrix}S & C^T \\ C & P\end{pmatrix}, \quad
v = \begin{pmatrix} Hx-z \\ x \end{pmatrix}.
```

Three steps of [symmetric elimination](../../Library/Numerics/LinearAlgebra/Symmetric/README.md)
leave the corrected covariance and mean in the trailing block and right-hand side.
The accumulator holds the squared Mahalanobis distance. The program never forms a matrix inverse.

The propagated state consists of two symmetric 7 × 7 matrices bounding the matrix
`[P x; xᵀ b]` in quadratic-form order. Here the scalar b accumulates the negative sum of
the accepted distances. The difference between the old and candidate scalar bounds gives
the gate interval. The program evaluates both matrix endpoints, mirrors one triangle and
pads each diagonal by the sum of its row's error radii. This retains correlations that
would be lost by propagating 49 unrelated intervals.

## What Lean proves

**After any finite list of calls from `initial`, a successful `coordinate` read
encloses the corresponding component of the exact real filter.** In
[Trace.lean](Trace.lean), `trace_coordinate` quantifies over the supplied binary64
inputs, all six coordinates and lists of any length. The rate, step length, noise,
impulse and threshold can vary from one frame to the next. The theorem also applies
to any prefix, including the empty list.

The real recurrence uses the HCW transition above. On a successful step with a fix,
`navigate_sound` proves that the innovation covariance is positive definite, the reported
interval contains the real squared Mahalanobis distance and the verdict agrees with
the exact threshold comparison. Equality belongs to the update branch. A successful
step without a fix returns the prediction.

| Source | What the proof establishes |
|---|---|
| [Prior.lean](Prior.lean) and [HCW.lean](HCW.lean) | The initial pair equals the prior. Each accepted transition entry encloses the specified HCW coefficient using the [interval sine and cosine bounds](../../Library/Numerics/Interval/Trigonometry.lean). |
| [Enclosure.lean](Enclosure.lean) and [Correction.lean](Correction.lean) | Both seven-term matrix products, the impulse, process variance, joint system, partial elimination and posterior array enclose their real counterparts. |
| [Block.lean](Block.lean) | The three real pivots give the same trailing block as the Schur complement. Its covariance is the Kalman covariance, its last column contains the updated mean and its last diagonal subtracts the squared distance. |
| [Schur.lean](../../Library/Numerics/LinearAlgebra/Symmetric/Schur.lean) and [Model.lean](Model.lean) | The gain minimizes quadratic risk under the stated hypotheses. The Joseph identity yields nonnegative posterior covariance for a symmetric nonnegative prior, nonnegative noise and invertible innovation covariance. |
| [Pivot.lean](Pivot.lean) and [Stages.lean](Stages.lean) | Positive pivots at the lower endpoint imply positive pivots at the true state. Partial elimination preserves quadratic-form order on the surviving block. |
| [Bounds.lean](Bounds.lean), [Extraction.lean](Extraction.lean) and [Padding.lean](Padding.lean) | Mirroring and the computed row budgets suffice for outward diagonal padding. Each successful save retains a symmetric pair enclosing the real state. |
| [Observation.lean](Observation.lean) and [Advance.lean](Advance.lean) | Both endpoints advance on the same branch as the real filter. The proof derives symmetry of the measurement noise from the checks and uses the accumulator to justify the distance comparison. |
| [Control.lean](Control.lean) and [Readout.lean](Readout.lean) | Failures preserve both stored matrices. A rejection saves the same matrices as a missing fix. The rounded extraction of each coordinate is sound. |

These are conditional guarantees. The proofs do not say that every input succeeds, that
a long trace remains narrow or that the physical motion and sensor errors follow the
model. They use the specified closed-form transition. They do not reprove the differential
equations solved in [PassiveSafety](../PassiveSafety/Model.lean).

## Numerical cross-check

[Cases.lean](../../tests/kalman/Cases.lean) exercises singular and asymmetric noise,
invalid fixes, an ambiguous gate and an outlier. The independent
[65-digit reference](../../tests/kalman/reference.py) checks the full augmented
matrix in both directions, all six coordinates, distances and decisions.

The tested 1,000-step run had **965 updates, 28 missing fixes and 7 rejected outliers**.
Every reference comparison passed. The largest position interval width was
1.1357 × 10⁻¹⁰ m. This is a numerical width around the calculated mean. The physical
position error can be much larger. The reference evaluates the trigonometric functions
by Taylor series, inverts the innovation matrix and uses the Joseph covariance update.

```sh
lake -R build Demos.Navigation.Trace Library.Numerics.Filters.Kalman.Soundness Library.Numerics.Filters.Kalman.Uart
make kalman
```

## Run the compiled program

With Node installed, run `make kalman-replay` from the repository root. This runs the
native examples, builds the modules, checks their emitted bytes in Lean and runs the
[WebAssembly host](../../tests/kalman/replay.mjs). The checked navigation module
is 26,547 bytes. All 1,000 calls matched the native trace bit for bit.

[Verified.lean](Verified.lean) exports `initial`, `navigate` and `coordinate`. The
host transfers ownership of the initial mean array to `initial`. Each `navigate`
call takes ownership of the old track and returns a new one. The host retains the
velocity increment, covariance and measurement arrays. It can call `coordinate`
six times on the returned track and then pass that track to the next step.

[Master.lean](Master.lean) proves that the three compiled exports initialize the
bracket, preserve it with the correct gate report and enclose the requested mean
coordinate on success. These theorems require the compiler's ready-store, ownership,
separation and memory premises. A trap-free call may still return an error status.
Always check it before using an estimate.

The covariance cannot be substituted for a guaranteed navigation-error box in PassiveSafety.
No mission data, hardware timing or sensor calibration is assumed here.
The [verification notes](../../tests/kalman/README.md) explain the choices behind these tests.
