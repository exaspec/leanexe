# Proofs for Wasm local declarations

The decoder reads a vector of counts and types before a function’s instructions.  The vector length gives the number of groups.  The decoder checks the sum of the counts against the local limit before expanding the vector.

For a count followed by a value type, `Wasm.Encoding.Grouped.parses_entry` composes `Wasm.Encoding.Decoder.parses_unsigned` with `Wasm.Encoding.Decoder.parses_valueType`.  `Wasm.Encoding.Decoder.parses_vec_map` also needs evidence that each entry consumes bytes.  The count encoding provides it even for a count of zero.  The [grouped encoder](../../../LeanExe/Encoding/Grouped.lean) proves the list identity in `Wasm.Encoding.Grouped.expand_groups` and carries it with the vector encoding in `Wasm.Encoding.Spec.GroupedLocals`.  `Wasm.Encoding.Grouped.parses_locals` therefore recovers the original types in index order.  Equality of the sums alone would allow a permutation of types.

The [vector size proof](../../../LeanExe/Encoding/GroupedSize.lean) of `Wasm.Encoding.Grouped.locals_size` uses `Wasm.Encoding.vector_produces` to count the length prefix and each entry.  By `Wasm.Encoding.Grouped.positive`, each count is positive, so its encoding uses at most as many bytes as there are locals in the group.  `Wasm.Encoding.Grouped.u32_mono` bounds the length prefix when the number of groups decreases.

When `omega` treats the lengths of two expansions as independent variables, the pair pattern in one expression may differ from the projections in the other.  The proof of the auxiliary bound in the same file simplifies both the induction hypotheses and the goal before comparing the lengths.
