# Specifications of optimized Wasm exports

A [master theorem](../../Verified/Master.lean) states what an export computes using a relation independent of the implementation.  For a represented input in the domain, the call requires a ready store, separation of the specified heap regions, and enough free memory.  Under those conditions the export returns without a trap.  The result satisfies the relation, the store remains ready, heap growth stays within the bound, and the call preserves every nonempty heap region disjoint from the objects it consumes.

The [optimized file theorem](../../Verified/Memory/Optimized.lean) supplies the decoding equation and module equivalence.  The equivalence preserves the export index, the readiness of both stores, and the available memory.  The same function witnesses the master statement on the decoded module.  The proof uses the original argument and result representations, domain, relation, tables, and heap bound.

The separate import [`Verified.Memory.Master`](../../Verified/Memory/Master.lean) supplies three ways to use these proofs.  For a checked file `opt.file`, `opt.file.master source` gives a module that decodes from the bytes and satisfies the source specification.  When several theorems need the same module, `opt.equivalent.master source` supplies the specification for `opt.module`, and `opt.file.decoded` identifies it with the decoded module.  Given proofs of initial readiness and available heap space in the source, `opt.file.initial` establishes both conditions for `opt.module`.  The proofs apply to every recipe and both local declaration encodings.

## Linear congruential generator

After `make build` and `make file-opt-lcg OPT=runtime`, `build/optimized/Oruntime/` contains `lcg.wasm`.  With this example beside it as `Example.lean`, `tests/axioms.sh build/optimized/Oruntime/Example.lean` checks the proof.  The [source theorem](../../Library/Random/Lcg/Master.lean) specifies the result of `jump` by iterating the recurrence once per requested step.  The heap bound reduces to zero.

```lean
import Verified.Memory.Master
import Library.Random.Lcg.Master

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization

open Function Library.Random.Lcg

optimized_file opt Library.Random.Lcg.compiled.module runtime "lcg.wasm"

theorem jumpFile : ∃ m, Wasm.Encoding.decode opt.bytes = .ok m ∧
    Master m compiled.tables "jump" (fun _ => 0) (fun _ => True)
      (fun (x : UInt64 × UInt64) (y : UInt64) => y.toNat =
        (fun s => (6364136223846793005 * s + 1442695040888963407) % 2 ^ 64)^[x.1.toNat]
          x.2.toNat) := by
  have h := opt.file.master jump_master
  rw [show compiled.jump.bound = fun _ => 0 from
    funext fun x => compiled.jump.bound_eq x.1 x.2] at h
  exact h

#print axioms jumpFile
```

The [automatic transfers](../verified-manual.md#optimized-wasm) use the defining import of the compiled module.  A separate import supplies `jump_master` here.  The [comparison with `advance`](jump.md) applies both master theorems to fresh instances and identifies their results for every input.

## Coverage

At [cc6d31499](https://github.com/exaspec/leanexe/tree/cc6d3149911af7c40ed4233ec10289af562350aa) Lean checked both transfer rules for all 358 [library master theorems](../../Library/Masters.lean) with each [encoding](grouped.md).  The [inventory](masters.csv) gives the source theorem, export, and SHA-256 digest of the runtime file with the standard encoding.  Of the 358 theorems, 346 concern 137 modules in the [registry](../../tests/verified/modules.txt).  The other twelve concern Fma, Uscale, and Kalman.  For those modules the check used [the canonical emitter](../../tools/Emit.lean) and [the Wasm optimizer](../../tools/Optimize.lean).

A scan of 538,049 project declarations looked for the [nine supported conclusions](../../tests/verified/OptimizedEntries.lean) and `Verified.Master`.  Each conclusion had to name the source module directly, after any outer binders.  The automatic inventory for the 319 registered modules contains 18,531 theorems from their defining imports.  The scan found [625 more](external.csv.gz) for 168 of the modules in 215 separate imports.  The separate check supplied those imports and applied the transfer rules to the additional theorems.  For Fma, Uscale, and Kalman it checked 143 transfers from the defining imports and the twelve library master theorems.

| Conclusion | Registered modules, separate imports |
|---|---:|
| `Verified.Master` | 360, including the 346 registered library theorems |
| `Wasm.Runs` | 88 |
| `LeanExe.Pipeline.ImplementsA` | 74 |
| `Verified.Call` | 55 |
| `Verified.CallSpec` | 48 |

Lean checked the proofs, LeanChecker replayed them, and the transitive axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`.  A check of the Lean objects compared each byte literal with the file and located the source theorem and transfer rule in the proof.  It compared each transferred statement with the source after replacing the module argument, including the 805 outer binders of 88 theorems.  For all 372 master theorems the check also inspected the existential conclusion, including the decoding equation and the use of the same witness in the specification.

## Initial memory

For both encodings of all 322 modules, Lean proved readiness and the exact [initial heap allowance](initial.csv).  For each source module the kernel checked that [`Heap.Within`](../../Verified/RuntimeFacts.lean) holds for the proposed byte count and fails for one more byte.  `Artifact.initial` gives readiness and the positive bound on the optimized module.  Equality of the initial stores and `Equivalent.within` transfer the upper limit.  The resulting theorem gives the condition for every requested byte count.

All 322 modules start with 16 pages.  The modeled memory cap is 65,535 pages of 65,536 bytes.  In 267 modules, including the 17 that differ from O3, the heap pointer starts at 4,096, leaving 4,294,897,664 bytes of possible growth.  In 55 modules it starts above constant tables.  The largest initial pointer, 39,424 in `libelementary`, leaves 4,294,862,336 bytes.  A host can impose a lower cap.  Each call still requires its argument representation, separation, domain, and capacity proofs.

## Reproduction

The [proof archive](specifications.tar.gz) includes the Lean sources, the theorem inventory in `public.csv`, and the initial memory inventory in `startup.csv`.  These commands prepare the registered files and extract the sources in a clean checkout after `make build`.

```sh
make opt-check OPT=runtime
make opt-check OPT=runtime GROUP_LOCALS=1
tar --keep-old-files -xzf docs/performance/specifications.tar.gz
```

The commands in `tmp/perf/specification-inputs.txt` emit Fma, Uscale, and Kalman and optimize each with both encodings.  `sha256sum --strict --check tmp/perf/specification-inputs.sha256` checks all nine files against the digests from AArch64 and x86-64.

The commands in `tmp/perf/specifications.txt` build and replay four shared modules, then 39 proof modules per encoding.  Each build has a corresponding axiom audit.  The checks compare the transferred statements with their sources and the byte literals with the emitted files.

The two sets of 39 modules gave the same 21,153 axiom reports.  The reports include intermediate lemmas and the proofs generated by `optimized_file` or `grouped_file`.  The `Room` examples prove the initial store result from equivalence for 182 modules.  The `Startup` examples use `Artifact.initial` for all 322.  The [coverage counts](#coverage) refer to distinct source statements.

At [9b119547b](https://github.com/exaspec/leanexe/tree/9b119547b698bc7b538e7fbcd5b955aa090db6b8), Lean rebuilt and replayed all [82 proof modules](masters-replay.csv) on the GB10.  For each runtime encoding, the statement checks confirmed all 637 transfers, including 805 outer binders, and all 322 initial heap bounds.  Each pair of axiom audits reached the same number of project declarations and constants.  The table gives elapsed seconds per command, including the axiom audit in the replay time.  A blank in `statement_check_s` marks a module with no separate statement check.  The two sets of checks ran concurrently.
