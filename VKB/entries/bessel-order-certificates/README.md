# Certify an individual Bessel value with rational enclosures

For a binary64 answer at a fixed positive input up to ten, first enclose the
real function. The input and output can both be exact rationals. Counting
steps from an approximate reference word leaves its own error unaccounted for.

Use `Library.Numerics.Float64.Bessel.OrderBounds.jn_ok` or
`Library.Numerics.Float64.Bessel.OrderBounds.yn_ok` with at least ten terms.
The four seed polynomials share `Library.Numerics.Float64.Bessel.SeriesBounds.series`.
The induction in `Library.Numerics.Float64.Bessel.OrderBounds.advance_ok` only needs
two seed enclosures and the recurrence. For the logarithm choose a shift making
the absolute offset from one small. A shift of two works at ten and zero works
near two. Increase the truncation lengths if propagation leaves too wide a radius.

Apply `Library.Numerics.Float64.Bessel.OrderAccuracy.sound` with the enclosure,
finiteness and a rational decision. The decision uses the absolute midpoint
minus the radius as a lower bound on the magnitude. A ball crossing zero can
therefore fail even for a very accurate result. For an odd negative order,
`Library.Numerics.Float64.Bessel.OrderAccuracy.opposite` reuses the positive
bound after checking that the two finite answers have opposite values.

In `tests/verified/BesselReal.lean`, see
`Library.Numerics.Float64.Bessel.OrderAccuracy.j10` for the first kind and
`Library.Numerics.Float64.Bessel.OrderAccuracy.center` for the second kind at both
signs of order 171. The latter uses
`Library.Numerics.Float64.Bessel.OrderAccuracy.yn_certificate`. Keep the closed
`decide +kernel` computations in a standalone check where the implementation
bodies are available. The reusable theorem only needs the rational test as a premise.
