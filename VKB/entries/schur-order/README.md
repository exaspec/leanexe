# Comparing two Schur complements

Use this for a symmetric elimination or measurement update with a matrix bound on the input. The order in `Library.Numerics.LinearAlgebra.Symmetric.Below` compares the two quadratic forms on every vector. Neither input has to be positive definite.

Compare candidate gains first. The identity `Library.Numerics.LinearAlgebra.Symmetric.risk_gap` completes the square. For a symmetric, invertible innovation with nonnegative quadratic form the excess at any other gain is nonnegative. With a common gain, `Library.Numerics.LinearAlgebra.Symmetric.risk_mono` compares the errors by congruence. Use `Library.Numerics.LinearAlgebra.Symmetric.schur_monotone` to specialize that comparison at the gain for the upper endpoint. Check invertibility at both ends.

Comparing individual entries of the inverse loses the order needed for a quadratic form. Even two symmetric matrices with the same diagonal and ordered off-diagonal entries can give opposite comparisons on (1, 1) and (1, −1). Bound symmetric entrywise errors by adding their absolute row sums to the diagonal as in `Demos.Navigation.Model.pad_bound`.

In `Demos.Navigation.Model.update_mono` a fixed offset in the cross covariance contributes the same two terms to each risk at a common gain. Cancel those terms before comparing. The iteration in `Demos.Navigation.Model.bracket_run` also needs a common branch at each step and one-sided bounds for both computed endpoints. A comparison at the midpoint alone cannot justify taking that branch.
