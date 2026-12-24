# Reading a byte from a folded word

For a nonempty list of at most eight bytes, a cyclic lookup in the corresponding byte array can use a single word. Fold from the right, shifting the accumulator left eight bits and taking its bitwise or with the widened head byte. The low byte is then the first list element. See the arithmetic argument in `Verified/Memory/Pack.lean`.

Prove first that bit `8 * i + j` of the word is bit `j` of byte `i` for an in-range index below eight and a bit below eight. Induct on the list, generalizing the byte index. The truncation in `UInt64.toNat_shiftLeft` preserves this bit by `Nat.testBit_mod_two_pow`. At index zero the shifted tail has zero low bits. At a successor index the head contributes nothing by `Nat.testBit_lt_two_pow`, and subtracting eight gives exactly the induction hypothesis.

For the lookup, the residue is in range for `LeanExe.Bytes.get` and multiplying it by eight gives at most 56. This discharges both the word multiplication bound and the shift reduction in `UInt64.toNat_shiftRight`. Apply `Nat.eq_of_testBit_eq` and rewrite the mask using `Nat.testBit_two_pow_sub_one`. Only the low eight bits need the induction lemma. The bound in `LeanExe.Bytes.get_toNat_lt` also suffices to clear the higher bits on the byte side.

This equality concerns the value. Reading the original data in a running module requires the independent [static read argument](../static-literal-read/README.md). Eliminating a copy also requires that no later user needs the allocated object.
