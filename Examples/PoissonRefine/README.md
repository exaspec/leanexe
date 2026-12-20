# A residual bound on coarse cells with a nodal bound on an aligned finer grid

## Problem and scope

[The comparison checker](../../Library/Numerics/Poisson/Comparison/README.md) bounds the error of a candidate `v` for the Dirichlet problem `-u'' = a` on `(0, 1)` with `u(0) = u(1) = 0` by `E + R / (8 m²)`, where `R` bounds the residual `|-v'' - a|` inside the `m` cells `[j/m, (j+1)/m]` and `E` bounds `|v - u|` at their nodes.  This example proves the bound `E + R / (8 (m k)²)` when `R` bounds the residual on the `m` coarse cells and `E` bounds `|v - u|` at the `m k + 1` nodes `i/(m k)` of a grid that refines them, and applies it to a report of [the learned operator's checker](../../Library/Numerics/Poisson/Learned/README.md) on 128 cells with a nodal bound on 1,024 cells that the caller proves.  Every quantity is an exact real number, and the candidate needs regularity only on each closed coarse cell.

[The general module](Grid.lean) holds `refined_bound`, and [the application and test module](Learned.lean) holds its application to `LearnedSpec` and the tests of alignment.  The declarations are in the namespace `PoissonRefine`, which does not depend on the modules' place under `Examples`, so a copy of the files under another root changes only the import of the general module in the second file.  Neither module defines a program, a compiled module, or an export.  [The journal](journal.md) records the independent reviews of the statements and of the implementation, the choices of the proofs, and their results.

## The argument

The fine cell `l` of the grid of `m k` cells lies in the coarse cell `l / k`, since `(l / k) k ≤ l < (l / k + 1) k` (`fine_cell_le`).  The candidate's regularity on the closed coarse cell therefore holds on the closed fine cell (`regularOn_mono`), and its residual bound inside the coarse cell holds inside the fine cell.  The comparison checker's `grid_bound` then applies on the fine grid: it translates each fine cell onto `[0, 1/(m k)]` and applies the stability estimate `poisson_stability` with the nodal bound at the cell's two ends.  The coarse nodes are nodes of the fine grid, so the candidate needs no regularity across them, and a candidate with a kink at a coarse node is inside the theorem.

Alignment suffices, and the tent `v(x) = 1 - |2x - 1|` shows that the statement without it is false at the strength of these premises.  With `a = 0`, `u = 0`, two coarse cells, and `R = 0`, the tent's error at the three fine cells' nodes `0, 1/3, 2/3, 1` is `0, 2/3, 2/3, 0`, while its error at `1/2` is 1, above `2/3 + 0/(8 · 3²)`.  The fine cell `[1/3, 2/3]` contains the coarse node `1/2`, where neither the regularity nor the residual premise constrains `v`.  The theorems state the bound for aligned grids and the failure for this misaligned one, and they make no claim about a misaligned mesh under further hypotheses, such as smoothness of `v` across the coarse nodes or other bounds.

## The application to a report of `learnedPoisson`

`learned_residual` takes a report `r` that `LearnedSpec P lo up N r` describes, with `lo.size = 129`, status 0 or 2, and the residual word's bits `0x40442b6a557a413b`.  The word's value is `5677235234816315 / 2^47`, about 40.3392 (`residual_word_value`), at most 41.  On status 0 or 2, `LearnedSpec` gives arrays that enclose the forcing and the prediction's second derivative on the 128 cells, with the prediction regular on each closed cell and the residual word above every residual term.  Each such set of arrays gives `|-v'' - a| ≤ 41` inside each cell for the prediction `v = prediction P`, so the existential of the specification loses nothing.

`learned_refined` adds a solution `u` of the problem with the checker's forcing and the caller's premise `|v(i/1024) - u(i/1024)| ≤ 3113/1000000` for `i = 0, …, 1024`, and applies `refined_bound` with `m = 128` and `k = 8`.  It concludes `|v x - u x| ≤ 3113/1000000 + 41/(8 · 1024²)` on `[0, 1]`, a bound of `408667761/131072000000`, about 0.00311789, together with the exact comparison of that bound with `3118/1000000`, which it undercuts by `2947/26214400000`, about `1.12 · 10⁻⁷`.  `learned_refined_lt` states the strict bound `|v x - u x| < 3118/1000000` at every `x` of `[0, 1]`.  The same `P`, the forcing, and `u` occur in every premise and the conclusion, `N` is any word, and the nodal premise is a statement about the exact prediction, which no run of the checker supplies.  The report enters only through `LearnedSpec`, which `learnedPoisson_master` gives for the export's report, and the theorems use its residual word and none of its other words.

## Theorems

| Theorem | Module | Statement |
|---|---|---|
| `refined_bound` | [`Grid.lean`](Grid.lean) | For `m, k > 0`, a solution `u` of `-u'' = a` with zero boundary values, a candidate `v` regular on each closed cell `[j/m, (j+1)/m]` with `\|-v'' - a\| ≤ R` inside it, and `\|v - u\| ≤ E` at each node `i/(m k)`, `i = 0, …, m k`: `\|v x - u x\| ≤ E + R / (8 (m k)²)` at every `x` of `[0, 1]`. |
| `regularOn_mono`, `fine_cell_le` | [`Grid.lean`](Grid.lean) | Regularity on a cell holds on every cell inside it, and the fine cell `l` lies in the coarse cell `l / k`. |
| `learned_residual` | [`Learned.lean`](Learned.lean) | For a report that `LearnedSpec` describes with `lo.size = 129`, status 0 or 2, and the residual bits `0x40442b6a557a413b`: the residual's value is at most 41, and the prediction is regular on each closed cell `[j/128, (j+1)/128]` with `\|-v'' - a\| ≤ 41` inside it. |
| `learned_refined` | [`Learned.lean`](Learned.lean) | Under those premises and `\|v - u\| ≤ 3113/1000000` at each `i/1024`, `i = 0, …, 1024`, for a solution `u`: `\|v x - u x\| ≤ 3113/1000000 + 41/(8 · 1024²)` on `[0, 1]`, and that bound is below `3118/1000000`. |
| `learned_refined_lt` | [`Learned.lean`](Learned.lean) | Under the same premises, `\|v x - u x\| < 3118/1000000` at every `x` of `[0, 1]`. |
| `residual_word_value` | [`Learned.lean`](Learned.lean) | The value of `0x40442b6a557a413b` is `5677235234816315 / 2^47`, by the kernel's evaluation of `Wasm.IEEE64.scaledValue`. |
| `tent_hypotheses` | [`Learned.lean`](Learned.lean) | With `a = 0` and `u = 0`, which solves the problem, the tent is regular on both coarse cells with residual 0 inside them, and its error at the nodes `i/3` is at most `2/3`. |
| `tent_exceeds` | [`Learned.lean`](Learned.lean) | `2/3 + 0/(8 · 3²) < \|tent(1/2) - 0\|`, with `1/2` in `[0, 1]`. |
| `alignment_needed` | [`Learned.lean`](Learned.lean) | With `RegularOn` and the residual bound on two coarse cells and the nodal bound at the nodes `i/3` of three fine cells, the bound with 3 in place of `m k` is false. |
| `tent_aligned_nodes` | [`Learned.lean`](Learned.lean) | On every aligned grid of `2k` cells, `k > 0`, a bound `E` on the tent's error at the nodes is at least 1, since the node `k` is `1/2`. |
| `tent_aligned_attained` | [`Learned.lean`](Learned.lean) | With `m = k = 2`, the tent's error at the nodes `i/4` is at most 1, and the bound `1 + 0/(8 · 4²)` equals its error at `1/2`.  With the first three conjuncts of `tent_hypotheses`, these are the premises of `refined_bound` with `E = 1` and `R = 0`. |

## Evidence

The commands below ran on an AArch64 Linux host with Lean v4.36.0, `LEAN_NUM_THREADS=2`, and the checked builds of the modules' imports.  The times are wall-clock times, and the sizes the peak resident size of the command.  `#print axioms` of each theorem of the table reports `propext`, `Classical.choice`, and `Quot.sound` and nothing else.

| Command | Result |
|---|---|
| `lake -R build Examples.PoissonRefine.Grid` | Built in 3.8 s, no diagnostics; 14 s and 1.2 GB for the command. |
| `lake build Examples.PoissonRefine.Learned Examples` | The module in 2.0 s and the root with the two imports in 2.2 s, no diagnostics; 8 s and 2.2 GB. |
| `lake env tests/verified/checked-env.sh lean FILE` with `#print axioms` of each theorem | The three standard axioms for each. |
| `make axioms-modules AUDIT_MODULES="Examples.PoissonRefine.Grid Examples.PoissonRefine.Learned"` | 33,678 declarations of the repository and 95,159 constants reached; only the three standard axioms; 13 s at 6.7 GB. |
| `make replay-modules REPLAY_MODULES="Examples.PoissonRefine.Grid Examples.PoissonRefine.Learned Examples" WORKERS=1` | The toolchain's LeanChecker replayed the two modules and the root; 9 s at 4.9 GB. |
| `make layout doc-links` | Passed. |

## Limits

`refined_bound` needs the nodal bound at every node of the fine grid, both ends included, and the regularity and residual bound on every coarse cell, and the theorems do not produce the nodal bound.  The application holds for the residual word `0x40442b6a557a413b` and 128 cells, and it uses the residual bound 41 in place of the word's exact value, which would give a bound smaller by about `7.9 · 10⁻⁸`.  The bounds hold on `[0, 1]`, outside which the problem constrains neither `u` nor the prediction.
