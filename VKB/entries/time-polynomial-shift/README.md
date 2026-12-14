# Translating and rounding a polynomial on a time interval

For an ascending row of coefficients, the coefficient of local power i in p(a+s)
is a sum over original powers j starting at i. In
[TimeShift](../../../Library/Numerics/Burgers/TimeShift.lean), summing over the
full square avoids a triangular index swap. In `eval_shift`, use `Finset.sum_comm`,
expand (s+a) with `add_pow`, then trim each inner sum to j+1 terms with
`Finset.sum_subset`. For the extra terms `Nat.choose_eq_zero_of_lt` supplies
zero even though natural subtraction in the exponent saturates.

For approximate rows, `row_bound` sums absolute coefficient discrepancies
weighted by powers of the interval length. At a join, compare the preceding
row evaluated at the right endpoint to the new constant coefficient. Do not
charge just the difference of the two constant coefficients. Both estimates
lift by `field_bound` to any finite basis bounded by one. For an energy estimate
one still needs to convert the pointwise bounds to the norm in that estimate
and show that the numerical implementation rounds the charges upward.
