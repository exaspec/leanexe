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
