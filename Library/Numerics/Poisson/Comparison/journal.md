# Comparison checker: journal of the run

The request asks for a verified WebAssembly module that bounds the error of a candidate `v` for `-u'' = a` on `[0, 1]` with zero boundary values from binary64 enclosures of `a` and `v''` on the cells of a uniform grid, enclosures of `v` at the nodes, and proposals `L` and `U` at the nodes from an untrusted solve.  The user approved an interface of eight arrays, a report of a status, a node, `B`, `E`, and `R`, five statuses, a core WebAssembly module, and the fixed tolerance `1 / 50` tested exactly.  The user made the sharp upper estimates of the words and the acceptance under bounded magnitudes and margins optional.

## Real analysis first

The comparison argument went into `Real.lean` before any program, with no binary64 arithmetic, so that the essential claims were checked before the representation questions.  The first design considered gluing the cell quadratics into one function concave on `[0, 1]`, which needs the monotonicity of its derivative across the nodes and a gluing lemma for `ConcaveOn` that Mathlib does not state.  The nodal argument replaced it: each cell's `Q - u` is concave by `concaveOn_of_hasDerivWithinAt2_nonpos`, exactly as `nonneg_of_deriv2_nonpos` of the Poisson family uses it, and Mathlib's `ConcaveOn.le_slope_of_hasDerivAt` and `ConcaveOn.slope_le_of_hasDerivAt`, found by a search of `Mathlib/Analysis/Convex/Deriv.lean`, compare the derivative at a shared node with the slopes of the two cells.  The solution's derivative at the node cancels, and the comparison inequality becomes the concavity of the nodal differences.  The discrete minimum principle takes the least minimizing index with `Nat.find`, which avoids an induction over the interpolation inequality.  Stating the upper bound for functions with `HasDerivAt` derivatives, rather than for `Solves`, made the lower bound one application to `-u` with `HasDerivAt.neg`.  The module built in 2.4 s after two rounds of corrections: `convert` of a product rule left `((fun x => q) - fun x => x) x`, which `simp only [Pi.sub_apply]` reduced, and `deriv_comp_const_add` takes its function and points explicitly.

The translation of a cell onto `[0, h]` was first inside `cell_stability`.  The first independent review observed that the statement did not show the translation, and the user had asked that the forcing and both functions translate by the same amount, so `translate_solves`, `translate_regular`, and `deriv_deriv_translate` became named theorems that state it.

## Program and checked compilation

The program computes `h² / 2` and `1 / (8 m²)` as intervals, `0.5 / (m · m)` and `0.125 / (m · m)` with the interval library's `div` and `mul`, since `1 / m` is not a binary64 number for most `m`.  It records the first failing interior node in a loop with the state `(status, node)` and allocates nothing.  The checked compilation took 26 s at a peak of 2.5 GB, and the generated bound is 0.  A size test of `m < 2^53` in the program makes the conversion of `m` exact without a premise.

`1 / 50` is not a binary64 number, and an outward-rounded `50 B ≤ 1` is inexact because `Library.Numerics.Bounds.endpoint` always moves a result one step.  The program compares `B` with the largest binary64 number at or below `1 / 50`, and `within_iff` proves the exact test through `LeanExe.ProofKit.F64Order.positive_word_lt_iff` and two integer inequalities on `Wasm.IEEE64.scaledValue` that the kernel decides.  No entry of either knowledge base covers a decimal threshold of this kind.

## Specification and proof of the program

The user asked for an explicit status partition and the equation of the checked calculation.  `CompareSpec` names the tests `Accepted`, `Confirmed`, and `WordsAccepted` and states each status as exactly one combination of them, with the words on status 0 or 2 equal to `nodalWord`, `residualWord`, and `boundWord`.  The specification therefore refers to the program's helpers, which the first review recorded as the cost of making the calculation explicit.

The proof states the input check as `ValidW`, validity with the other arrays' sizes modulo `2^64`, under the single premise `aLo.size < 2^64`.  This let the composable theorem `poissonCompare_certified` keep that one premise, while `poissonCompare_sound` takes all eight and converts with `validW_iff`.  A size premise is needed because `toUInt64` of a size wraps at `2^64`.  `report_cases` gives the report in four cases, and each clause of `CompareSpec` follows by case analysis with the uniqueness of the first failing node.  Two tactic problems recurred.  `simp only [..., ↓reduceIte]` closes an equation `x = x` inside a goal to `True`, after which `rfl` as an argument of an anonymous constructor fails, and `by simp` fixed it.  `Decidable` instances for `Accepted` and `Confirmed` were needed for `if` in `nodeTest_eq`.  The whole proof module builds in about 4 s.

## Independent reviews

The first review received the request and the statements without proofs.  It found the specification's status 3 tied to the rejections of the program's helpers with no theorem that a rejection means overflow, no kernel examples beyond eight cells, no finiteness of `B` in the composable theorem, report fields unconstrained on failure statuses, and the translation hidden in `cell_stability`.  It also showed with a concrete array of `2^64 + 1` words that the composable theorem's premise is necessary.  The specification gained clauses that fix the node and the words on failure statuses, the composable theorem gained the finiteness of `B`, the translation lemmas were named, the kernel examples gained every mesh of `2^k` cells for `k` from 0 to 8 and an example with interval enclosures, a negative solution, and a nonconstant forcing, and the tests gained the two empirical properties of non-spurious failure.  The overflow theorem was left out: `gridFactor` on one cell divides by an interval whose lower end is below 1, which the interval library's `div_bounded` does not cover, and the user had made the magnitude clause optional.

The second review received the revised statements without proofs.  It found that the first
boundary-candidate example did not test the boundary node, since the candidate's error at the node
`1 / 2` alone already exceeded `2^-7`, and it proposed a candidate that differs from the accepted
one only at the node 0, `(17 / 16) x (1 - x) + (5 / 256) max(0, 1 - 4 x)`, whose kink lies at a
node, which a program that skips the boundary nodes in `E` would accept.  It found that
`example_solution` named no solution, and it listed examples that the kernel did not evaluate: the
lower comparison's failure, the two other boundary inequalities, and overflows in a second
difference and in `B`.  The examples now cover each, `example_solution` states the bracket and the
bound for `x (1 - x)`, and the documentation of `Accepted`, of the meshes, and of the interval
example no longer states facts that no theorem proves.  It also observed that `Solves` asks for a
second derivative at the nodes, so a forcing with a jump at a node has no solution in that sense,
which the README now states.

A third review checked `poissonCompare_callSpec`, added after the second review in the form of
`Verified.CallSpec` that the first proposal named.  It found the statement correct for its function,
index, and argument order, and it noted that the export's name, the bound of 0, and the restriction
to calls on the same module come from `poissonCompare_export`, `compiled.poissonCompare.bound_eq`,
and the host, which the theorem's documentation now states.

## Kernel examples

`decide +kernel` evaluated the main example on four cells in about a second.  A generator over `Array.range` blocked the kernel with "Reduction got stuck", which a small test traced to `Array.range`, defined through `Array.ofFn`; `List.range` with `toArray` reduces.  The evaluation on 256 cells took 81 s at a peak of 15 GB, so the meshes are in their own module, `Meshes.lean`, which took 123 s.  The certified corollary of the main example needed the exact values of its literals, which `Wasm.IEEE64.scaledValue` of each literal by `decide +kernel` and `norm_num` gave, as the existing Poisson checker's example does.

## Tests

The module's cases, 55 at first and 59 after the second review, passed in Wasmtime, in the C translation compiled with CompCert 3.18 for AArch64, and on bare metal under QEMU.  The bare-metal driver reads `build/verified/cases.txt`, which `make case-lines` writes from every generator; the run used a copy of this module's lines in that file and removed it afterwards.  The family's check recomputes the outward-rounded tests and words in Python's binary64 arithmetic with `math.nextafter`, compares the reports bit for bit, and checks the remaining clauses in rational arithmetic with the exact solutions of quadratic forcings.  A first fault run divided by zero when a corrupted status 0 reached the clauses of status 0 on an empty array, and the check now stops at the validity clause for invalid arrays.  All eight seeded faults were detected.

## Knowledge bases

leanexe's entries on kernel evaluation of a loop in a module and on definitions that the kernel evaluates explained the `import all` lines and the blocked `Array.range`, and the Poisson family's `nonneg_of_deriv2_nonpos` showed the use of Mathlib's concavity lemma.  leanexe's knowledge base had no discrete comparison argument, no translation of `poisson_stability` to a cell, and no exact test against a decimal tolerance.
