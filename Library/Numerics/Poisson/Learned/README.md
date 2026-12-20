# A verified checker of a learned operator for the one-dimensional Poisson problem

## Problem and scope

This checker bounds the error of a trained Fourier neural operator as a solution operator of the Dirichlet problem `-u'' = a` on `(0, 1)` with `u(0) = u(1) = 0` and the forcing `a(x) = sin 2πx + cos(4πx)/2`.  The certified object is the exact continuum model of the network: output channel 0 of the network family's `netMap` with the caller's 1,177 binary64 parameter words read as exact reals, the kinds `#[0, 1, 0, 2, 0, 1, 0]`, the widths `#[1, 8, 8, 4, 4, 8, 8, 1]`, the modes `#[0, 0, 0, 16, 0, 0, 0]`, the period 1, and the input `a` (`prediction` of [the specification](Spec.lean)).  The caller supplies only the words `P`, proposals `lo` and `up` of lower and upper values of the solution at the `m + 1` nodes `i / m`, and the number `N` of samples of the lift's coefficients; the checker computes every enclosure itself.  The family is in `Library/Numerics/Poisson/Learned`, namespace `Library.Numerics.Poisson.Learned`, compiled module `libpoissonlearned`, export `learnedPoisson`, and its tests are in `tests/poissonlearned` and `tests/TestSupport/Modules/PoissonLearned.lean`.

## Program

[The program](Program.lean) checks the sizes first, in a test that reads no element (`shapeOk`): 1,177 parameter words, proposals of one size `m + 1` with `m` a power of two from 1 to 256, and `N` a power of two from 32 to 2048.  It then checks the words (`entriesOk`): finite parameters and proposals, `lo ≤ up` at each node, and proposals that bracket 0 at both ends.  It computes the coefficients of the four lifted channels once with [the lift's](../../Fourier/Lift/README.md) `liftCoeffsWith`, at the trigonometric tables that the wrapper passes, and evaluates the network on the `2m + 1` cells of the mesh `0, 0, 1/m, 1/m, …, 1, 1` (`meshPoints`), whose even cells are the nodes and whose odd cells the closed cells `[j/m, (j+1)/m]`.  The first three layers are the lift's `liftJetWith` on each cell (`liftedField`), the Fourier layer is [the network's](../../Fourier/Fno/README.md) `affineCell` plus `spectralCell` with the same coefficient arrays on every cell (`fourierField`), and the last three layers are the network's affine and tanh cells (`affineLayer`, `tanhLayer`).  The forcing's jets on the closed cells give `aLo` and `aHi`, the output's second-derivative intervals on the closed cells give `dLo` and `dHi`, and its value intervals on the nodes give `vLo` and `vHi` (`enclosuresWith`).  [The comparison checker](../Comparison/README.md)'s `poissonCompare` then decides the proposals and returns the report.  Status 1 means invalid input and 3 a rejected step before the comparison, each with node 0 and zero words; otherwise the report is the comparison's, in which status 3 names the node of a rejected interval and 4 the first unconfirmed interior node.

| Status | Meaning | node | B, E, R |
|---|---|---|---|
| 0 | certified, `50 B ≤ 1` exactly | 0 | finite, nonnegative |
| 1 | invalid input, inadmissible proposals included | 0 | 0 |
| 2 | certified, `50 B > 1` | 0 | finite, nonnegative |
| 3 | a rejected step: the coefficients, a layer, a forcing jet, or an interval or word of the comparison | the first interior node, for a rejected interval of the comparison; 0 otherwise | 0 |
| 4 | the first interior comparison fails with accepted intervals | that node | 0 |

The mesh's points are binary64 quotients `⌊k/2⌋ / m`, exact for these `m`, so the cells are the comparison checker's cells and the forcing's enclosures equal those that the lift's export `forcingJet` returns at the binary64 nodes.

## Specification

[The specification](Spec.lean) reads every word as its exact real value.  `ValidLearned` states the accepted input.  `Encloses6 P m …` states that six arrays on `m` cells enclose the forcing on the cells, the prediction's second derivative inside them with the prediction continuous on each closed cell and twice differentiable inside it, and the prediction at the nodes, in the sense of the comparison checker's `Enclosures`.  `LearnedSpec`, the master relation, names no definition of this program, and its clauses of statuses 3 and 4 use the comparison checker's tests `FirstFailure` and `Accepted`: the status is one of the five, 1 exactly for invalid input; the words are 0 on statuses 1, 3, and 4 and the node 0 on 0, 1, and 2; status 4 names the first failing interior node with accepted intervals, and status 3 node 0 or the first failing node with a rejected interval, for arrays that enclose the forcing and the prediction; on status 0 or 2, `B`, `E`, and `R` are finite and nonnegative, `E + R / (8 m²) ≤ B`, arrays that enclose the forcing and the prediction satisfy the comparison inequalities over the proposals and lie within `E` and `R`, and every solution `u` lies between the proposals at the nodes and within `B` of the prediction on `[0, 1]`; status 0 means `50 B ≤ 1` and status 2 `50 B > 1`.  Only status 1 has both directions in `LearnedSpec`, and its existential arrays do not determine the node, so a program that refused valid input with status 3, or named an earlier node for arrays with a wider enclosure, would meet it; `LearnedCall` excludes both.  `LearnedCall`, the relation of the call theorem, adds the program's own arrays `enclosures P N m`, its failed steps `Fails` (the coefficients, a layer's field, or a forcing jet), both directions of statuses 3, 4, and 0 or 2 in terms of `Fails` and of the comparison checker's tests on those arrays, the first failing interior node of those arrays as the report's node, and the report as `poissonCompare` of those arrays and the proposals, with the comparison checker's relation `CompareSpec`.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `learnedPoisson_master` | [`Master.lean`](Master.lean) | The export `learnedPoisson`, called from a ready store on any arguments with room for its bound, returns without a trap a report that `LearnedSpec` describes. |
| `learnedPoisson_call` | [`Master.lean`](Master.lean) | Function 144 is the export `learnedPoisson`; `Verified.CallSpec` of the Lean function `learnedPoisson`, the program equation; and `LearnedCall` of its result for every argument that the parameters represent and for vectors of fewer than `2^63` words. |
| `learnedPoisson_exact` | [`Proof.lean`](Proof.lean) | The Lean function meets `LearnedCall`. |
| `exact_solves`, `exact_unique` | [`Real.lean`](Real.lean) | `u⋆(x) = (8 sin 2πx + cos 4πx − 1)/(32π²)` solves the problem, and every solution equals `u⋆` on `[0, 1]`. |
| `success_meaning` | [`Example.lean`](Example.lean) | A report of status 0 that `LearnedSpec` describes gives `50 B ≤ 1`, `\|v − u⋆\| ≤ B` on `[0, 1]`, and the proposals around `u⋆` at the nodes. |
| `netMap_three` to `netMap_seven`, `forcing_eq_lift`, `coeff_eq_coeffC` | [`Real.lean`](Real.lean) | The first three layers of `netMap` are the lift's channels `field P c`, the later layers are `layerMap` at the offsets 52, 1128, 1168, and 1168, the forcing is the lift's, and the network's coefficient is the bridge's. |
| `mesh_value`, `mesh_valid` | [`Mesh.lean`](Mesh.lean) | Each mesh point is finite and equals `⌊k/2⌋ / m` exactly, from a kernel table of the 520 points, and the mesh is a mesh of `[0, 1]`. |
| `lifted_fieldJets`, `fourier_fieldJets`, `output_fieldJets` | [`Field.lean`](Field.lean) | The fields enclose the third, fourth, and seventh layers of the exact model on every cell. |
| `derived_facts`, `enclosures_fail`, `enclosures_ok`, `shapeOk_iff`, `entriesOk_iff` | [`Proof.lean`](Proof.lean) | The program's arrays in both cases of `Fails`, their enclosures, and the input checks as `ValidLearned`. |
| `learnedPoisson_bound_le`, `learnedPoisson_bound_128`, `learnedPoisson_bound_max`, `learnedPoisson_room`, `initial_room` | [`Bound.lean`](Bound.lean) | At most `9824 N + 133200 m + 85000` bytes on input that passes the size check and 0 on other input; 27,194,376 bytes for `m = 128`, `N = 1024`; at most 54,303,752 bytes for every input; room for the bound in every store whose `top` lies at most 3 GiB into memory under a cap of 65,535 pages, among them the store in which the module starts. |
| `learnedPoisson_exports`, `learnedPoisson_exports_nodup`, `learnedPoisson_imports`, `learnedPoisson_type`, `learnedPoisson_memory`, `learnedPoisson_tables`, `learnedPoisson_initial` | [`Master.lean`](Master.lean) | The complete exports of every kind, their distinct names, no imports, the entry's type `(i64, i64, i64, i64) → (i64, i64, f64, f64, f64)`, 16 to 65,535 pages with data segments of 168 and 24 bytes at 4096 and 4264, the tables `invPi` and `halfPi`, and the readiness of the store in which the module starts, which holds each table at its address. |
| `compiled.validity` | [`Validity.lean`](Validity.lean) | `Wasm.Encoding.Spec.Validity.Module compiled.module`, by the WASI reflector's `emitValidity`. |
| `learnedPoisson_binary_of_encode` | [`Binary.lean`](Binary.lean) | Bytes that encode the module are a valid binary of a module with the properties `BinaryFacts`: validity, the exports, distinct names, no imports, the entry's type, and the master and call theorems. |
| `libpoissonlearned_file`, `libpoissonlearned_file_decode`, `libpoissonlearned_binary` | [`File.lean`](File.lean) | `build/verified/libpoissonlearned.wasm` holds the encoding of the module, decodes to it, and is a valid binary with `BinaryFacts`. |
| `stored_compare`, `stored_run` | [`Stored.lean`](Stored.lean) | By the kernel's evaluation, `poissonCompare` on the measured arrays of the stored operator at `N = 1024` on 128 cells and the supplied proposals returns status 0 with `B = 0.014678406182232089`; for every `P` that is valid input with those proposals and whose program arrays are those words, the export's Lean function returns status 0 with that `B`, and the prediction lies within `B` of `u⋆` on `[0, 1]`. |
| `example_short`, `example_grid`, `example_boundary`, `example_valid` | [`Example.lean`](Example.lean) | By the kernel's evaluation, status 1 for 1,176 words, for `N = 48`, and for an upper proposal below 0 at `x = 1`, and `ValidLearned` of the zero network with the proposals `±x(1 − x)` on four cells. |

`#print axioms` of each theorem of the table reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Premises and conclusions

| The theorems assume | The theorems prove |
|---|---|
| A store that `Verified.Ready` states ready: the allocator's invariant and the trigonometric tables at 4096 and 4264 (`learnedPoisson_initial` for the store in which the module starts) | The call returns without a trap the exact result of the Lean function and leaves a ready store |
| Arguments represented in memory as borrowed arrays and a word, which the host allocates with `alloc` apart from the tables, and no moved object | Every borrowed array and every region of the heap is kept, and the result lies outside them |
| Room for `compiled.learnedPoisson.bound`: `top` plus the bound at most `65536` times the cap (`learnedPoisson_room` from `top ≤ 3 GiB` and the cap 65,535) | `top` rises by at most the bound, which `learnedPoisson_bound_le` bounds in closed form |
| The host's cap of 65,535 pages and its placement of the arguments; Wasmtime's agreement with Talos's semantics and the decoder of [the trusted base](../../../../docs/trusted-base.md) | — |

## Evidence

[The journal](journal.md) records the choices of the program and the proofs, the failures along the way, and the findings of the independent review of the statements.  The commands below ran on an AArch64 Linux host with Lean v4.36.0, two Lean threads, Wasmtime 44, Node, and CompCert 3.18 for AArch64.

| Command | Result |
|---|---|
| `lake -R -K leanThreads=2 build Library.Numerics.Poisson.Learned.Compiled` | 335 s at a peak resident size of 6.4 GB. |
| `lake build Library.Numerics.Poisson.Learned.Master Library.Numerics.Poisson.Learned.Example` | The proofs; the kernel examples take 75 s at 14 GB. |
| `make emit-libpoissonlearned file-libpoissonlearned` | A module of 82,892 bytes; the file theorems hold. |
| `make cases-libpoissonlearned` | 26 cases agree with native Lean in Wasmtime, with the allocation checks. |
| `make native-verified-libpoissonlearned` | 145 of 145 functions and 3 of 3 exports translated to C, `clightgen`'s reading equal to the translation, and the 26 cases agree. |
| `tests/baremetal/verified.sh libpoissonlearned` | The 26 cases agree on QEMU's AArch64 virt machine without an operating system. |
| `make poissonlearned WORKERS=4` | Every report agrees with the stored reply and with the separate exports, the certificate's clauses hold in rational arithmetic, and the five seeded faults are detected, in 108 s. |

These are measurements of the compiled module on the stored operator of [the Poisson FNO fixture](../../../../tests/poissonfno/companion.json) with the supplied proposals of [`proposals.json`](../../../../tests/poissonlearned/proposals.json), which were computed from the forcing enclosures of the separate exports with a slack of `2^-20` on each side; they are not theorems:

| N | m | status | B | E | R | ms per call |
|---|---|---|---|---|---|---|
| 512 | 64 | 2 | 0.042451307449312844 | 0.03753083173548577 | 161.23 | 230 |
| 512 | 128 | 2 | 0.033591450346491934 | 0.03253597548589892 | 138.34 | 450 |
| 512 | 256 | 2 | 0.030244317154812347 | 0.030008494129828804 | 123.64 | 720 |
| 1024 | 64 | 2 | 0.021398434727256544 | 0.019690531210618763 | 55.96 | 230 |
| 1024 | 128 | 0 | 0.014678406182232089 | 0.014370642643467131 | 40.34 | 410 |
| 1024 | 256 | 0 | 0.011664995193655285 | 0.011601739339262685 | 33.16 | 720 |
| 2048 | 64 | 0 | 0.016172711775596281 | 0.015229635653779555 | 30.90 | 270 |
| 2048 | 128 | 0 | 0.0099946361599533157 | 0.0098551331324377035 | 18.28 | 450 |
| 2048 | 256 | 0 | 0.0071603077369385912 | 0.0071373011638179084 | 12.06 | 1290 |

Each report equals, bit for bit, the reply that the separate exports gave when the proposals were made and the reply of a composition of the exports `forcingJet`, `liftJet`, `liftCoeffs`, `spectralJet`, `jetAffine`, `jetAdd`, `jetLayer`, and `poissonCompare` of the modules `fourierlift`, `spectral`, `libjets`, and `libpoissoncmp` in Node's engine (`tests/poissonlearned/separate.mjs`), whose bytes equal those that answered the proposals.  Each call leaves exactly its three argument blocks allocated and makes between 84,176 and 335,312 allocations.  The exact solution lies between the proposals at every node, by rational enclosures of `π`, sine, and cosine.  [The family's check](../../../../tests/poissonlearned/check.py) also requires status 1 with node 0 and zero words for twenty malformed inputs, status 4 at the changed node for an upper proposal lowered and a lower proposal raised at node 32, and status 3 with zero words for an overflowing weight, with node 0, and for an overflowing proposal at node 1, with node 1.

## Composition from another program

A program that needs the checked bound composes in one of two ways.  A host calls the export of `build/verified/libpoissonlearned.wasm`, whose file theorem `libpoissonlearned_binary` carries `BinaryFacts`, among them the master and call theorems, to the file's bytes; `learnedPoisson_initial` and `learnedPoisson_room` discharge the store's readiness and room, and `success_meaning` turns a report of status 0 into the bound against `u⋆`.  A Lean program that calls the checker in its own `verified_compile` lists the definitions of [the compiled module](Compiled.lean) in that order, with the bridge's `samplesFinite` and never its alias `allFinite`, and calls `learnedPoissonWith` with the tables `Library.Numerics.Float64.Trig.invPi` and `Library.Numerics.Float64.Trig.halfPi`; `learnedPoisson_exact` holds of `learnedPoisson`, which equals `learnedPoissonWith` at those tables by `rfl`, and transfers to the caller's program through its own `implements` theorem.  A theorem about the result needs only `LearnedSpec` or `LearnedCall` and the import of `Library.Numerics.Poisson.Learned.Proof`.

## Limits

The kernel checks the [comparison](Stored.lean) on the stored arrays.  Applying `stored_run` to the fixture at 1,024 samples and 128 cells requires a valid input, a parameter count below `2^63`, and equality of the checker's enclosure record with `storedEnclosed`.  The tests compare reports from the combined and separate exports.  Equal reports alone do not establish equality of the intermediate arrays.

Evaluating the complete lift in one reduction reached a time limit at 32 samples.  A calculation split at the array of samples can prove each entry, use extensionality to replace the array, and check the transforms one channel at a time.  The network's `FnoLimits` theorem concerns `coeffField` and supplies no acceptance guarantee for the alternative coefficients used here.

The error theorem gives an upper bound.  A bound above the tolerance leaves the size of the true error unresolved.  The allocation bound counts every block at full cost.  The call theorem assumes a ready store with room for that allocation and arguments represented in memory.

## References

- Ryan Hsiang, Robert Joseph George, and Anima Anandkumar, *Function-Space Certification for Neural Operators*, arXiv:2611.09038v1, 2026.
- The model repository `neuraloperator/function-space-certification-no`, revision `37e934e27391857f101d8ea3e202fd6576a08db9`, checkpoint `models/poisson_1d/solution.pt`, MIT License, whose notice [the fixture](../../../../tests/poissonfno/companion.json) carries.
