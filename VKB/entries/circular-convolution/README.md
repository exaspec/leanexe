# Circular convolution and the sign of the transform

For a product of spectra, the inverse transform at position `k` involves a shift by each input index `j`.  Natural subtraction truncates when `j > k`.  The two cases in `Library.Numerics.Fourier.Fft.Exact.lag` give the circular shift, and `Library.Numerics.Fourier.Fft.Exact.lag_lt` supplies the range premise of inversion.

`Library.Numerics.Fourier.Fft.Exact.shift_phase` combines the negative phase of the first input with the positive phase of the inverse.  Multiplying both sides by the inverse phase at `j` cancels the forward phase.  In the wrapped case, the remaining exponent includes a multiple of the transform length.  The period removes that multiple.  `Library.Numerics.Fourier.Fft.Exact.cyclic` interchanges two finite sums and uses `Library.Numerics.Fourier.Fft.Exact.idft_dft` on the shifted index.

`Library.Numerics.Fourier.Fft.Exact.bluestein_eq` applies the convolution with enough zero padding to keep both signs of the lag distinct.  For two real inputs packed into one complex signal, `Library.Numerics.Fourier.Fft.Exact.mirror` uses the same phase identity with `k = 0`.  `Library.Numerics.Fourier.Fft.Exact.unpack_fft` then recovers the two spectra by addition and subtraction.
