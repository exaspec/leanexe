# Pass a narrower buffer through a writer

When a caller fills a word array only to read each low byte, try a projection that maps the low-byte operation over the array. Check first whether any branch compares whole words, retains the old array or observes its address. Each such use needs its own argument.

Prove the writer commutes with the projection for every cursor. For a single update rewrite with `Array.set!_eq_setIfInBounds`, then `Array.map_setIfInBounds` and `Array.setIfInBounds_def`. Split on the bound of the mapped array. A split on the original size can miss the dependent test in the byte update. Out of range both updates keep the same value. See the array example `Verified.Reflect.set_map_eq` and the low-byte proof in `Verified/Memory/Narrow.lean`.

Lift the step with `Verified.Reflect.loop_map`. For an outer array fold, include the cursor in the projection and keep its value unchanged. Rewrite with `Array.foldl_toList` and induct on the list generalizing the starting state. See `Verified/Examples/Lines/LinesProof.lean` and [the entry on in-place byte writes](../bytes-set-in-place/README.md).

For WASM, prove the original and rewritten entries against a common result using `Verified.Call.spec`. Each `Verified.CallSpec` gives a sufficient heap growth bound. A difference of bounds alone says nothing about the exact number of allocator calls. When the implementation computes a candidate and the proof uses a separate module, apply `Wasm.Encoding.decode_encode` on both sides of a successful encoding equality with the local limits checked. This guards the entire module, including transitive callees. See `LeanExe/Optimization/Validate.lean`.
