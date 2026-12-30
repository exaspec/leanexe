# Comparing two exports of the same file

The [linear congruential generator](../../Library/Random/Lcg/Program.lean) and [xorshift](../../Library/Random/Xorshift/Program.lean) each export two ways to compute the state after `n` steps.  `advance` runs the recurrence `n` times.  `jump` makes 64 passes, one per bit of `n`.  Each pass squares the current map and includes the current power in the result when the bit is set.  The linear congruential generator (LCG) represents the map by two coefficients.  Xorshift uses 64 columns of 64 bits each.

## Agreement and resource bounds

For each [runtime file](../../LeanExe/Optimization/README.md#runtime-profile), the proof establishes that both exports return the same word for every 64-bit seed and step count.  Each call starts in a fresh instance.  The [LCG specification](../../Library/Random/Lcg/Master.lean) uses iteration modulo 2⁶⁴.  The [xorshift specification](../../Library/Random/Xorshift/Master.lean) uses iteration on bit vectors.

The proof keeps the two heap bounds separate.  Both `advance` calls and the LCG `jump` leave the heap pointer at its initial value of 4,096.  The xorshift `jump` allows [36,920 bytes of growth](../../Library/Random/Xorshift/Verified.lean).  The kernel checks that the initial store has room in each file.

[`Runs false`](../../LeanExe/Pipeline/Aborts.lean) gives a fuel threshold for each call.  At or above both thresholds, the returned words agree.  A [Wasm rewrite](../../LeanExe/Optimization/README.md#proof-boundary-and-extension) must preserve the outcome at every fuel value, including exhaustion, and the effects on the store.  The caller selects the export.

## Repeated calls

The [batch proofs](batches.md) cover repeated calls on one instance, including the untimed call at the start of each batch.  The [additional Lean sources](comparisons.tar.gz) apply `Batch.result` to each export.  Rewriting with [LCG's](../../Library/Random/Lcg/Jump.lean) or [xorshift's](../../Library/Random/Xorshift/Jump.lean) `jump_eq` gives the same result at every return for every seed and step count.

The LCG proof permits any number of calls.  For `k` calls to xorshift's `jump`, the heap pointer stays at or below `4,096 + k × 36,920` at each return.  The file's memory cap allows 116,329 calls at that bound.  The timed batches of 17 calls including warm-up have a bound of 631,736 bytes.  Each measured xorshift `jump` in a fresh instance allocated and freed 65 blocks.  The other three exports recorded zero allocations and frees.

## Timing

The [measurements](jump.json.gz) at [cc6d31499](https://github.com/exaspec/leanexe/tree/cc6d3149911af7c40ed4233ec10289af562350aa) used Wasmtime 44.0.0, seed 7, and [17 step counts](jump-times.csv) from zero through 1,048,576.  Two trials each alternated the order of the two exports over twelve pairs of processes.  The timer includes the Wasmtime call and excludes compilation.  Each process timed 16 calls for xorshift.  For the LCG it timed 2,048 calls below 65,536 steps and 64 calls otherwise.  The driver compared the last output of each process with Lean.

The times at 1,048,576 steps are medians in microseconds per call.  The last column gives the median of the 24 paired time ratios.

| Generator | CPU | `advance` µs | `jump` µs | `advance` / `jump` |
|---|---|---:|---:|---:|
| LCG | Ryzen 3 PRO 7330U | 970.4 | 0.319 | 3,049 |
| LCG | Cortex-X925 | 916.9 | 0.340 | 2,697 |
| LCG | Cortex-A725 | 1,246.9 | 0.541 | 2,307 |
| Xorshift | Ryzen 3 PRO 7330U | 1,457.5 | 739.7 | 1.97 |
| Xorshift | Cortex-X925 | 1,299.7 | 528.3 | 2.46 |
| Xorshift | Cortex-A725 | 1,856.7 | 961.9 | 1.93 |

For the LCG, `advance` took less time at 128 steps and `jump` took less at 256 on all three cores.  For xorshift at 524,288 steps, the median ratios were 0.98 on Ryzen, 1.23 on the X925, and 0.97 on the A725.  The two algorithms share the same optimized file.  These ratios measure the caller's choice of export.

## Reproduction

The commands use a clean checkout after `make opt-master` and [the standard scalar batch proof](batches.md#reproduction).  The [archive](comparisons.tar.gz) contains both encodings' proof sources, the input generator, its output, and the measurement program.  The grouped check uses `ScalarGrouped` and `PerformanceJumpGrouped` in the corresponding commands.

```sh
tar --keep-old-files -xzf docs/performance/comparisons.tar.gz
lake env tests/verified/checked-env.sh lean -j1 -R tmp -o .lake/build/lib/lean/Verified/PerformanceJump.olean tmp/Verified/PerformanceJump.lean
make replay-modules REPLAY_MODULES=Verified.PerformanceJump axioms-modules AUDIT_MODULES=Verified.PerformanceJump
lake env tests/verified/checked-env.sh lean -j1 --run tmp/perf/JumpCases.lean >tmp/perf/jump-expected.txt
cmp tmp/perf/jump-cases.txt tmp/perf/jump-expected.txt
make build/performance/process
uv run tmp/perf/jump-trials.py 2 1
uv run tmp/perf/jump-trials.py 2 2
```

The two numbers after the program name select the logical CPU and trial.  Both trials use the standard encoding.

## Checked example

After `make build`, `make opt-master` emits both files under `build/optimized/Oruntime/` and checks the [proofs of agreement](../../tests/memory/Master.lean).

The lemma `agree` transfers both [master theorems](masters.md) to the same decoded module.  It applies `result` to each theorem to obtain a function satisfying the relation and a proof that the export computes it from the initial store.  Uniqueness of the result identifies the two functions.

## Eight steps per update

The [x86-64 Rust reference](baseline.md#time-per-call) for the LCG applies the affine map `0xb59dda5f38413d21 * x + 0x5b21778e3c8666a8` once per eight steps, then applies the single step for the remainder.  At 1,048,576 steps the loop updates the state 131,072 times.  The runtime Wasm `advance` updates it 1,048,576 times.  Each update takes one multiplication and one addition.

[Repeated squaring](../../Library/Random/Lcg/Period.lean) gives the two coefficients modulo 2⁶⁴.  The proof groups the recurrence into blocks of eight and rewrites the result relation of both Wasm exports for every seed and count.  The arithmetic proof covers the constants seen in the disassembly.  The Rust compiler and executable remain outside the proof.

After `make opt-master`, `tests/axioms.sh tmp/perf/Eight.lean` checks the example saved at that path.

```lean
import Verified.Memory.Master
import Library.Random.Lcg.Master

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Function Library.Random.Lcg

namespace Eight

def block (x : UInt64) : UInt64 := 0xb59dda5f38413d21 * x + 0x5b21778e3c8666a8

theorem eight : step^[8] = block := by
  have h : doubled multiplier increment 3 = (0xb59dda5f38413d21, 0x5b21778e3c8666a8) :=
    by decide +kernel
  rw [show step = affine multiplier increment from rfl, show (8 : Nat) = 2 ^ 3 from rfl]
  funext x
  rw [iterate_two_pow, h]
  rfl

theorem batches (n : Nat) (x : UInt64) :
    step^[n] x = step^[n % 8] (block^[n / 8] x) := by
  calc
    step^[n] x = step^[n % 8 + 8 * (n / 8)] x :=
      congrArg (fun i => step^[i] x) (Nat.mod_add_div n 8).symm
    _ = _ := by rw [iterate_add_apply, iterate_mul, eight]

def spec (x : UInt64 × UInt64) (y : UInt64) : Prop :=
  y = step^[x.1.toNat % 8] (block^[x.1.toNat / 8] x.2)

theorem relation :
    (fun (x : UInt64 × UInt64) (y : UInt64) => y.toNat =
      (fun s => (6364136223846793005 * s + 1442695040888963407) % 2 ^ 64)^[x.1.toNat]
        x.2.toNat) = spec := by
  funext x y
  rw [← toNat_iterate, batches, spec]
  exact propext UInt64.toNat_inj

optimized_file out Library.Random.Lcg.compiled.module runtime "../../build/optimized/Oruntime/lcg.wasm"

theorem file : ∃ m, Wasm.Encoding.decode out.bytes = .ok m ∧
    Master m compiled.tables "advance" (fun _ => 0) (fun _ => True) spec ∧
    Master m compiled.tables "jump" (fun _ => 0) (fun _ => True) spec := by
  have a := out.equivalent.master advance_master
  have b := out.equivalent.master jump_master
  rw [relation, show compiled.advance.bound = fun _ => 0 from
    funext fun x => compiled.advance.bound_eq x.1 x.2] at a
  rw [relation, show compiled.jump.bound = fun _ => 0 from
    funext fun x => compiled.jump.bound_eq x.1 x.2] at b
  exact ⟨out.module, out.file.decoded, a, b⟩

#print axioms eight
#print axioms batches
#print axioms relation
#print axioms file

end Eight
```
