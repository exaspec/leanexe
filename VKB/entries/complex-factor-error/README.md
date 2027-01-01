# Errors of complex factors

A rotation table can cover a fraction of a turn.  The largest index bounds the error of forming an angle in binary64.  The error of multiplying by a table entry depends on the modulus of the complex error.

For a fraction `m/n ≤ r` with `1/2 ≤ r ≤ 1`, `Library.Numerics.Fourier.angle_error_of_ratio` bounds the rounded angle’s error by `19 r / 2^53 + 2^-1072`.  `Library.Numerics.Fourier.twiddle_of_angle` adds the error of evaluating the sine and cosine.  Both coordinates share the same bound.

Adding the two coordinate bounds gives twice the individual bound.  `Library.Numerics.Fourier.Fft.factor_norm` uses the sum of their squares.  A rational upper bound `δ` needs only `0 ≤ δ` and `2 ε² ≤ δ²` for a coordinate bound `ε`.  `Library.Numerics.Fourier.Fft.butterfly_of_norm` propagates the operand’s error with multiplier `1 + δ`.

In `Library.Numerics.Fourier.Fft.table_approx_tight`, the index lies below half the transform length.  `Library.Numerics.Fourier.twiddle_half` gives `ε = 15 / 2^53`.  `Library.Numerics.Fourier.Fft.stage_error` uses `δ = 22 / 2^53` since `2 · 15² ≤ 22²`.
