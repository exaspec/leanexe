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

## What has been checked

| Evidence | Scope |
|---|---|
| [Schur.lean](../../Library/Numerics/LinearAlgebra/Symmetric/Schur.lean) | Lean checked the real gain equation, optimality in quadratic-form order, covariance decrease, the Joseph identity and a Schur-complement comparison. |
| [Model.lean](Model.lean) | Lean checked monotonicity of the prediction and shifted update under the stated symmetry, order and innovation hypotheses. It also checked the projection formula for each block, nonnegativity of exact posterior covariance under the model hypotheses, and preservation of the bracket over a sequence with common decisions and outward endpoint bounds. |
| [Bounds.lean](Bounds.lean) | Lean checked the row-sum padding inequality, the off-diagonal width inequality for a principal block, and the gate comparisons given a distance enclosure. |
| [Extraction.lean](Extraction.lean) | Lean checked that padding by the row sums of a symmetric error budget brackets the ideal matrix, and that two ordered symmetric bounds imply the coordinate and diagonal-difference inequalities. |
| [Control.lean](Control.lean) | Lean checked that failure leaves both stored matrices unchanged. For a nonempty fix, successful updates and rejections agree with the reported distance interval. A rejection returns exactly the same matrices as coasting. |
| [Readout.lean](Readout.lean) | Given a symmetric matrix bracket, every successful call to the binary64 `coordinate` routine encloses the exact mean in that coordinate. Given a distance enclosure and a finite threshold, the branch agrees with the real comparison. |
| [Cases.lean](../../tests/kalman/Cases.lean) | Native tests include a singular covariance, an asymmetric covariance, invalid fixes, a threshold crossing and an outlier that must give the same prediction as a missing fix. |
| [reference.py](../../tests/kalman/reference.py) | A 65-digit Decimal replay checks the entire augmented matrix in both directions, all six coordinates, distances and decisions. |

The tested 1,000-step run had **965 updates, 28 missing fixes and 7 rejected outliers**.
Every reference comparison passed. The largest position interval width was
1.1357 × 10⁻¹⁰ m. This is a numerical width around the calculated mean. The physical
position error can be much larger. The reference evaluates the trigonometric functions
by Taylor series, inverts the innovation matrix and uses the Joseph covariance update.

```sh
lake -R build Demos.Navigation.Readout Demos.Navigation.Control Library.Numerics.Filters.Kalman.Soundness Library.Numerics.Filters.Kalman.Uart
make kalman
```

[Verified.lean](Verified.lean) defines a separate `verified_compile` target. Use
`make kalman-wasm` for the two module builds, byte checks and axiom audit. These builds
remain unconfirmed. An end-to-end proof connecting the executable transition, partial
elimination and rounding budgets to the real filter over a trace is still open.
The covariance cannot be substituted for a guaranteed navigation-error box in PassiveSafety.
No mission data, hardware timing or sensor calibration is assumed here.
The [verification notes](../../tests/kalman/README.md) explain the choices behind these tests.
