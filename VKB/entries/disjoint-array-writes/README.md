# Disjoint writes to an array

A loop computes several elements per iteration.  The output positions can be nonconsecutive, and the iterations can visit their groups in any order.  The goal is equality with the array that `LeanExe.build` constructs one element at a time.

`Library.Numerics.Fourier.Fft.Partition.bounded`, `Library.Numerics.Fourier.Fft.Partition.disjoint`, and `Library.Numerics.Fourier.Fft.Partition.cover` establish the range, unique writer, and inverse coordinates of each position.  `Library.Numerics.Fourier.Fft.Partition.scatter_get` uses `LeanExe.Dialect.get_set` to characterize one iteration at any position.  Rewriting the equalities in nested conditionals with `rw` can leave a decision procedure of the wrong type.  `simp only` with the equivalences for the indices updates those procedures.

`Library.Numerics.Fourier.Fft.Partition.scheduled` uses `LeanExe.Dialect.loop_induction` with an invariant over the groups visited so far.  Any position in a visited group holds the prescribed value.  The invariant places no restriction on the other positions.  Coverage of the schedule gives the equality at termination.

`Library.Numerics.Fourier.Fft.Partition.stage_eq` instantiates the schedule with the identity order.  `Library.Numerics.Fourier.Fft.Partition.core_eq` composes the result across stages.  Each stage reads an immutable input buffer.  An in-place algorithm would also need to preserve the inputs of later iterations.

When a computation works on independent rows, [split the input at a row boundary](../../../Library/Numerics/Fourier/Fft/Chunks.lean).  First prove that the full batch passes the checks exactly when both pieces do.  On success, `Library.Numerics.Fourier.Fft.Rectangle.blocks_ext` reduces output equality to length and equality on each row.  On failure, combining an empty output with any other output must reject the whole batch.  [The list proof](../../../Library/Numerics/Fourier/Fft/SplitBatch.lean) inducts on the remaining pieces and keeps the first piece nonempty, since the empty array denotes rejection.
