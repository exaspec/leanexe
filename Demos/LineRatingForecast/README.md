# Line rating with a certified temperature forecast

This demo composes [the trajectory checker](../../Library/Numerics/Trajectory/README.md) with [the line rating demo](../LineRating/README.md).  A forecast of a conductor's temperature from an earlier measurement, certified by the checker, establishes the premise of the line rating's safety theorem that the conductor's temperature at the snapshot's time lies below the snapshot's bound, which the line rating demo takes from a sensor.

## Problem and scope

The trajectory checker bounds the solution error of a scalar ODE by certified residual and initial-condition bounds through a stability estimate, interval by interval of time, and proves the bound for a compiled program.  The question of this demo is whether such a bound can establish a premise of an existing safety theorem.  The line rating demo's `Demos.LineRating.Theorems.rate_sound` states that under an accepted steady-state rating an overhead conductor stays at or below its maximum temperature `T_max` over the rating's window, for every trajectory of the IEEE Std 738-2012 heat balance that meets the premises `ModelUntil` and carries at most the rating.  One of those premises, `temp_start`, states that the temperature at the snapshot's time `t_m` is at most the snapshot's bound `tempHigh`.

This demo distinguishes the objects as follows.  The physical conductor is modeled by the demo's `Trajectory`, a set of functions of time whose relation to the conductor the premises state.  Before the snapshot, the forecast model bounds the conductor's heating less its cooling by `C F(T)`, where `F` is the polynomial whose coefficients are the real values of five binary64 words `f`, and a comparison argument bounds the temperature by the solution of `T' = F(T)` from the measured bound.  The candidate is the trajectory checker's piecewise polynomial in the forecast's local time.  The computation is the gate of [the program](Program.lean) in binary64 interval arithmetic, and the artifact is the WebAssembly module `lineratingforecast` with its C translation.  The demo's rating comes from the separate module `linerating`, which the demo's `Demos.LineRating.Module.linerating_rate` relates to its Lean function `rate`.

## Specification and algorithm

[The specification](Spec.lean) states the forecast's assumptions in `ForecastUntil x f hi t0 t1`, over the forecast interval `[t0, t1]` with `t1 = t_m`:

| Premise | Statement | Kind |
|---|---|---|
| `start` | The temperature at `t0` is at most `hi`. | Measurement |
| `continuous` | The temperature is continuous on `[t0, t1]`. | Environment, as in the demo |
| `deriv` | Before `t1`, `rate` is the right derivative of the temperature. | Environment, as in the demo |
| `balance` | Before `t1`, the demo's heat balance `C · rate = I² R(T) + q_s − q_cool(t, T)` holds. | Model, as in the demo |
| `heating` | Before `t1`, `I² R(T) + q_s − q_cool(t, T) ≤ C F(T)` at the conductor's temperature. | Model of the forecast |
| `capacity` | `C > 0`. | Model |

The premises stop before `t1`, so that the current and the weather may change at the snapshot's time: the current before `t_m` may exceed the rating that the snapshot grants for the window after it, and the trajectory's single `rate` at `t_m` belongs to the window.  `ModelAfterStart x p q t` states the premises of `ModelUntil` other than `temp_start`, as the implication `x.temp q.time ≤ q.tempHigh → x.ModelUntil p q t`, which every trajectory that meets the other premises satisfies.

The gate takes the forecast's field `f`, its candidate `c` of `n` coefficients to a segment of length `h`, the start interval `[lo, hi]`, the tube radius `rad`, and the snapshot's bound word `th`.  It runs `certify`, encloses the temperature at the forecast's end by the last segment's polynomial at `h` widened by the last bound `e`, `hornerI p (point h) + [−e, e]`, and compares the enclosure's upper end `B` with `th` as a double, exact up to `2^53`.  `GateClaim` states its result:

| Status | Condition | Claim |
|---|---|---|
| 1 | Exactly when the input fails `Valid` or `th > 2^53` | None |
| 2 | The checker does not certify every segment, or the end's enclosure overflows | A valid input |
| 0 | `B ≤ th` | From every start in `[lo, hi]` a solution over the horizon exists, and every such solution ends at most `B` |
| 3 | `B > th`: the forecast's tube reaches above the bound | As for 0, with `B > th` |

The forecast model is the heat balance of a Drake 26/7 ACSR conductor in the demo's units, temperatures in cK and time in s, with the parameters of `tests/linerating/ieee738.py`, the demo's implementation of the standard's formulas.  The forecast's weather is fixed: air at `T_a` = 40 °C and a wind of 0.61 m/s perpendicular to the conductor.  The bounds that make `heating` hold are a current of at most 1,000 A, a resistance at most its line through the 25 °C and 75 °C values, which the demo also uses, solar heating at most 900 W/m² on the demo's absorptivity times diameter of 22,512 μm, a cooling at least `h_c (T − T_a) + s (T⁴ − T_a⁴)` at the conductor's temperature `T` between 45 °C and 100 °C, with emissivity 0.8 and `h_c` the least ratio of the script's convective cooling to the temperature difference over those temperatures, scaled by the margin of 0.98 that the demo's cooling table uses, and a heat capacity of at least the demo's bound of 1,300 J/(m·K).  [The check](../../tests/lineratingforecast/check.py) computes the exact coefficients of `F(T) = (I² R(T) + q_s − h_c (T − T_a) − s (T⁴ − T_a⁴)) / C` with `C` at that bound and rounds each upward to a double, so that the polynomial of `f`, with coefficients 35.98, −8.151·10⁻⁴, 0, 0, and −3.082·10⁻¹⁸ in cK/s, is at least `F` at every absolute temperature.  Its steady state is 97.11 °C.  Below that temperature `F` is positive, so the bound with `C` at its lower end covers every larger capacity.  The forecasts of the evidence stay between 60 °C and 97 °C.

## Theorems

| Theorem | Module | Statement |
|---|---|---|
| `gate_master` | [Master](Master.lean) | The export `gate`, called from a ready store with room for `compiled.gate.bound` on any arguments, returns without a trap a result that meets `GateClaim`. |
| `gate_claim` | [Proof](Proof.lean) | The Lean function `gate` meets `GateClaim` for arrays of fewer than `2^29` elements. |
| `comparison` | [Theorems](Theorems.lean) | A continuous function on `[0, L]` whose right derivative is at most `F` of its value stays at or below every solution of `y' = F(y)` on `[0, L]` that starts at or above it. |
| `forecast_le` | [Theorems](Theorems.lean) | Under `ForecastUntil` over `[t0, t1]`, the temperature at `t0 + s` is at most the value at `s` of every solution of `y' = F(y)` on `[0, t1 − t0]` that starts at `hi`. |
| `forecast_rate_sound` | [Theorems](Theorems.lean) | With a gate result of status 0 on the snapshot's word `xs[2]`, which `snapshotOf` reads as `tempHigh`, an accepted rating of `xs`, the forecast's premises over the horizon that ends at `t_m` with the gate's `hi`, the other premises of `ModelUntil` from `t_m` to `t`, and a current at most the rating, the temperature at `t_m` is at most `B` and stays at or below `T_max` from `t_m` to `t`. |
| `forecast_admits` | [Theorems](Theorems.lean) | For such a gate result and rating, some trajectory meets the forecast's premises, `ModelUntil`, and the current bound together, so `forecast_rate_sound` is not vacuous. |

`forecast_rate_sound` derives `temp_start` and assumes nothing about the temperature at `t_m`.  The gate's claim provides the solution of `y' = F(y)` from `hi` over the horizon and bounds its end by `B ≤ tempHigh`.  `forecast_le` bounds the temperature by that solution: before `t1` the heat balance and `heating` give `rate ≤ F(T)`, and `comparison` applies Mathlib's `image_le_of_deriv_right_lt_deriv_boundary'` to the difference against the fences `ε exp((K + 1) t)`, with `K` a Lipschitz constant of `F` on the solution's range widened by 1, and lets `ε` tend to 0.  `rate_sound` then concludes.  The trajectory of `forecast_admits` follows the solution of the forecast from `hi` up to `t_m` and then cools at a constant rate under the snapshot's bounds, so its rate at `t_m` is the right derivative of the window.

The theorems of the table use the trajectory checker's `certify_certified`, `poly_segment`, `segment_size`, `add_hi_finite`, and `lipschitz_of_deriv`, the polynomial family's `hornerI_encloses`, the interval library's `make_sound` and `encloses_add`, `toFloat_exact` of the binary64 reductions, the demo's `rate_sound`, `rate_iff`, and `line_valid`, and Mathlib's `image_le_of_deriv_right_lt_deriv_boundary'`.  Every theorem of the table depends on `propext`, `Classical.choice`, and `Quot.sound` alone.

## Evidence

The check, `make lineratingforecast`, builds each candidate with the trajectory check's Taylor integrator in exact rationals, steps of 60 s with 10 coefficients from 60 °C unless the case states another start, calls the gate in Wasmtime with the snapshot's bound, and calls the line rating module's `rate` on the snapshot of the demo's summer example, ambient 35 to 40 °C, wind at least 0.61 m/s from any direction, irradiance at most 1,000 W/m², with that bound.  The composed decision accepts when the gate returns status 0 and the rating is accepted.  The reference column gives the larger end temperature of the model's solutions from `lo` and `hi`, by Taylor steps of 15 s in rationals rounded to `2^-220`, and the spread is half the distance between them.  The reference is no enclosure: `gate_master` states the bound, and the reference measures its width; every bound lies above it.

| Case | Start | Minutes | Gate | `B` | Reference | Spread | Rating | Decision |
|---|---|---|---|---|---|---|---|---|
| Start known to 0.1 °C | 60 ± 0.1 °C | 30 | 0 | 95.474 °C | 94.178 °C | 0.0084 °C | 778 A | Accept |
| Start known to 0.25 °C | 60 ± 0.25 °C | 30 | 0 | 97.431 °C | 94.191 °C | 0.0210 °C | 778 A | Accept |
| Tube too broad | 60 ± 0.5 °C | 30 | 3 | 100.692 °C | 94.212 °C | 0.0420 °C | 778 A | Reject |
| Point start at the bound | 60.5 °C | 30 | 0 | 94.212 °C | 94.212 °C | 0 | 778 A | Accept |
| Point start | 60 °C | 30 | 0 | 94.170 °C | 94.170 °C | 0 | 778 A | Accept |
| Shorter horizon | 60 ± 0.1 °C | 10 | 0 | 81.125 °C | 80.943 °C | 0.0452 °C | 778 A | Accept |
| Tube too broad | 60 ± 0.1 °C | 45 | 3 | 101.270 °C | 96.309 °C | 0.0023 °C | 778 A | Reject |
| Tube radius exceeded | 60 ± 0.1 °C | 60 | 2 | – | 96.894 °C | 0.0006 °C | 778 A | Reject |
| Point start at the bound | 60.1 °C | 60 | 0 | 96.894 °C | 96.894 °C | 0 | 778 A | Accept |
| Radius 1 °C | 60 ± 0.1 °C | 30 | 2 | – | 94.178 °C | 0.0084 °C | 778 A | Reject |
| Radius 100 °C | 60 ± 0.1 °C | 30 | 0 | 97.798 °C | 94.178 °C | 0.0084 °C | 778 A | Accept |
| Bound 90 °C, below the forecast | 60 °C | 30 | 3 | 94.170 °C | 94.170 °C | 0 | 778 A | Reject |
| Bound 101 °C, above `T_max` | 60 ± 0.1 °C | 30 | 0 | 95.474 °C | 94.178 °C | 0.0084 °C | hot | Reject |

The representative rejection is the start known to 0.5 °C.  The flow contracts the start's spread to 0.04 °C after 30 min, while the Lipschitz tube of the checker, which bounds `|F'|` and takes no account of the sign `F' < 0`, grows from 0.5 °C to 6.5 °C and reaches 100.69 °C, above `T_max`.  The longer horizons fail for the same reason: at 45 min the tube from 0.1 °C reaches 101.27 °C, and at 60 min it exceeds the radius of 10 °C.  The composed theorem needs only the upper end `hi` of the start, since `comparison` bounds the trajectory by the solution from `hi`, so a candidate computed from the measured bound with a point start establishes the same premise with a tube of the residual alone: from 60.5 °C over 30 min, and from 60.1 °C over 60 min, the gate accepts.  A caller of the composition should therefore pass `lo = hi` with a candidate from `hi`, since `lo` enters the gate's tube and not the composed theorem.  The radius is the tube's half-width and determines its Lipschitz constant: a radius of 1 °C is exceeded before the horizon's end, and a radius of 100 °C, over which `|F'|` is larger, widens the bound from 95.47 °C to 97.80 °C.  [The cases](../../tests/TestSupport/Modules/LineRatingForecast.lean) of `make cases-lineratingforecast`, `make native-verified-lineratingforecast`, and `make baremetal-verified-lineratingforecast` compare the gate in Wasmtime, its C translation compiled by CompCert, and that translation on bare-metal AArch64 under QEMU with native Lean on 19 inputs, among them every kind of malformed input and the bound `2^53` and the next word above it.

## Limits and follow-on

The theorem's model premise is the inequality `heating`, which holds under the bounds of the specification's section on the current, the resistance, the solar heating, and the cooling.  Only the script's evaluation on a grid with a margin, as for the demo's cooling table, supports the inequality that the standard's convective cooling is at least `h_c (T − T_a)` over the forecast's temperatures, and no theorem states it.  The bound holds for conductor temperatures from 45 °C to 100 °C under the fixed weather.  A conductor below ambient, or a forecast whose weather varies, needs another field, and no lemma derives `heating` from separate bounds on the current, the resistance, the solar heating, the cooling, and the capacity, which the specification's section states.  The measurement bound `hi` is a premise, as the sensors' intervals are premises of the line rating demo.  The two artifacts are separate modules: `gate_master` and the demo's `linerating_rate` relate each to its Lean function, and `forecast_rate_sound` composes the Lean functions' claims, so a run of both modules needs both theorems and no theorem covers a host that calls them.  The statements bound no width: a gate that returned an inflated `B`, or status 2 on every valid input, would meet `GateClaim`, and only the tests show the split between statuses 0 and 3.

The gate rejects intervals of starts from which every solution stays below `T_max`, since the Lipschitz tube grows while the flow contracts, as the table shows.  The point start at the measured bound avoids it for this composition, and a one-sided Lipschitz constant in the trajectory checker, the upper end of `F'` on the tube, would also accept the intervals and every longer horizon.  The short-term rule, `Demos.LineRating.Theorems.short_sound`, assumes the same start premise through `ShortUntil` and grants a longer duration for a lower `tempHigh`, so a forecast bound below `T_max` would lengthen it.  Its composition takes the same form and is not part of this demo.

The demo consists of this directory, its cases and check, and its registration in `Demos.lean`, the Makefile, `lakefile.lean`, `tests/verified/modules.txt`, `tests/verified/numerics.txt`, `tests/verified/case-generators.txt`, the demos' README, the index, and the manual's table of checks.  `tests/trajectory/check.py` runs its checks only as a script, so that this check imports its Taylor integrator.
