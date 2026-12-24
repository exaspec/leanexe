# Reading a byte from a static literal

Use this for a WASM byte read when the source is in the literal pool and the proof has no allocated buffer for it. The same address argument applies to any readable byte range described by `Verified.Bytes.At`.

From the pool's validity and a successful `Verified.Bytes.literalOffset`, apply `Verified.Bytes.LiteralPool.Valid.literal`. With the static invariant and a nonempty literal, the first projection of `Verified.Bytes.LiteralPool.Static.literal` gives the same fact. The second projection gives the heap region for framing. A region of readable bytes need not have an allocation header.

Compare the unsigned index to the length before reducing the address to 32 bits. In the in-bounds case, `Verified.Bytes.At.index_address` justifies that conversion, the memory field discharges the load's bound, and `Verified.Bytes.At.read8` identifies its result. In the other case, use `LeanExe.Bytes.get_eq_zero` without a load. Reducing the index first would make an index of 4294967296 indistinguishable from zero.

The source load in `Verified.Bytes.wp_copyByte` uses this range reasoning independently of the destination heap buffer. The branch and widening steps in `Verified.Bytes.wp_get` illustrate the other half of the argument. Applying that entire theorem to a static address would leave a buffer representation premise that literal-pool validity alone cannot supply.
