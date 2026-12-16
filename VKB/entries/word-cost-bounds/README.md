# Checking a work budget in word arithmetic

Use this approach when a word-sized cost is compared to a caller's limit before entering
nested loops. State the reservation in natural numbers and guard the dimensions before
computing the word value. A bound on a product after word multiplication can miss wraparound.

First split any cases with empty rows. In `Library.Numerics.Burgers.budgetRows_exact`, the
second derivative has no terms at length one. Subtracting two in word arithmetic in that case
would produce a large word. On the longer branch, rewrite the comparisons with
`UInt64.le_iff_toNat_le`, simplify the numeric literals, then use `UInt64.toNat_sub_of_le`.

In `Library.Numerics.Burgers.budgetCost_exact`, bound each product with `Nat.mul_le_mul`.
Rewrite `UInt64.toNat_mul` and `UInt64.toNat_add` and use `Nat.mod_mul_mod`, `Nat.mul_mod_mod`,
`Nat.mod_add_mod` and `Nat.add_mod_mod` to leave one outer modulus. Apply `Nat.mod_eq_of_lt`
with the product bounds. The remaining arithmetic is linear in the bounded products.
Asking `omega` to infer the product bounds from the individual dimension bounds fails.

Keep the tally of reads separate from the word proof.
`Library.Numerics.Burgers.coefficient_bound` compares a sum of derivative lengths to the
reservation. `Library.Numerics.Burgers.budget_decision` transfers the decision to natural
numbers.  Count calls on each execution path, including repeated uses of the same expression.
In `Library.Numerics.Burgers.cellBounds`, one `let` shares a derivative across three uses.
The [load counter](../../../tests/burgers/reads.mjs) checks the tally on a copy of the
emitted module by counting loads whose addresses fall inside the coefficient arrays.

Guard a scan with an `if` when its cost assumes a checked array length.  The compiler
[evaluates both operands of `&&`](../verified-source-costs/README.md), so a length
comparison in a conjunction cannot prevent the scan.  `Library.Numerics.Burgers.valid`
checks every length before the branch that reads the arrays.  An oversized array with a
small declared dimension tests that boundary.
