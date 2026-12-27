# Comparing two exports of the same file

The [linear congruential generator](../../Library/Random/Lcg/Program.lean) and [xorshift](../../Library/Random/Xorshift/Program.lean) each export two ways to compute the state after `n` steps.  `advance` runs the recurrence `n` times.  `jump` makes 64 passes, one per bit of `n`.  Each pass squares the current map and includes the current power in the result when the bit is set.  The linear congruential generator (LCG) represents the map by two coefficients.  Xorshift uses 64 columns of 64 bits each.

## Agreement and resource bounds

For each [runtime file](../../LeanExe/Optimization/README.md#runtime-profile), the proof establishes that both exports return the same word for every 64-bit seed and step count.  Each call starts in a fresh instance.  The [LCG specification](../../Library/Random/Lcg/Master.lean) uses iteration modulo 2⁶⁴.  The [xorshift specification](../../Library/Random/Xorshift/Master.lean) uses iteration on bit vectors.

The proof keeps the two heap bounds separate.  Both `advance` calls and the LCG `jump` leave the heap pointer at its initial value of 4,096.  The xorshift `jump` allows [36,920 bytes of growth](../../Library/Random/Xorshift/Verified.lean).  The kernel checks that the initial store has room in each file.

[`Runs false`](../../LeanExe/Pipeline/Aborts.lean) gives a fuel threshold for each call.  At or above both thresholds, the returned words agree.  A [Wasm rewrite](../../LeanExe/Optimization/README.md#proof-boundary-and-extension) must preserve the outcome at every fuel value, including exhaustion, and the effects on the store.  The caller selects the export.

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
