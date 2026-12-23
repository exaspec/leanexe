# Symmetric block elimination

[Program.lean](Program.lean) shares the elimination step used by
[Gate](../../../../Demos/Gate/README.md) and [Navigation](../../../../Demos/Navigation/README.md).
An `Elim` holds a row-major interval matrix, a right-hand side, an accumulated quadratic
form and a status. `reduceBlock d m` eliminates only the first m rows and columns.
Callers supply a symmetric real model and must check every interval they consume.
The step refuses a pivot unless its lower endpoint is positive.

For one state and one observation, take predicted variance 5, measurement variance 4,
predicted mean 200 and reading 202. The joint matrix has rows (9, 5) and (5, 5).
Starting with right-hand side (−2, 200) and accumulator 0, one pivot leaves variance
20/9, estimate 200 + 10/9 and squared distance 4/9. The [scalar example](../../Filters/Kalman/README.md)
computes the same update by two weights.

[Schur.lean](Schur.lean) proves the gain equation, excess risk identity, optimality in
quadratic-form order, covariance decrease, Joseph identity and a Schur-complement
comparison theorem. Check the real algebra using
`lake -R build Library.Numerics.LinearAlgebra.Symmetric.Schur`.
The [loop invariant](../../../../Demos/Gate/EliminationProof.lean) relates every
accepted interval after a partial elimination to the corresponding scalar real recurrence.
In the [navigation example](../../../../Demos/Navigation/Stages.lean), three pivots on
the joint system give the trailing covariance, mean and accumulated distance. Each pivot
preserves the matrix order when the lower pivot is positive.
