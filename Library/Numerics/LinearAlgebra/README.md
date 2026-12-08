# Linear algebra

| Family | Functions |
|---|---|
| [Binary64](Float64/Program.lean) | `dot`, `axpy`, `grid`, `matVec`, `matMul`, `matMulT`, and `add`. |
| [Binary32](Binary32/Program.lean) | `scale32`, `axpyArray32`, `matVec32`, `add32`, and `linear32`. |
| [Quadrature contractions](Interval/Contraction/README.md) | `weightedSum` and `complexWeightedSum`, sums of interval weights times interval values in the interval library's arithmetic, widened by a remainder, the complex product as `(ac - bd, ad + bc)`. |
| [Interval affine maps](Interval/Affine/README.md) | `intervalMatVec`, `intervalAffine`, and `intervalAffineBatch`, outward-rounded interval affine maps built row by row on `intervalDot`. |
| [Binary32 channel contractions on the GPU](Interval/Channel32/README.md) | `chanAffine32`, an interval channel contraction in binary32 by error inflation, one PTX thread per output, with its launch theorem on the NVIDIA GPU. |
| [Host checks for the binary32 channel kernel](Interval/Channel32Host/README.md) | `check32` and `unpack32`, the check of a launch's shape and tensor lengths and the conversion of a contiguous binary32 tensor into the kernel's buffer, with the host program of a launch and its theorem. |
| [Interval channel contractions](Interval/Channel/README.md) | `channelMatVec` and `channelAffine`, the interval affine maps on boxes stored channel first, the layout of PyTorch's `einsum("oi,i...->o...")`. |
| [Interval](Interval/README.md) | `intervalDot`, an outward-rounded interval dot product. |
| [Inflated](Inflated/README.md) | `dotEnclosure`, an interval dot product rounded to nearest and widened by a computed error bound. |
| [Inflated affine map](Inflated/Affine/README.md) | `intervalAffineInflated`, an interval affine map built row by row on the error-inflated enclosure of `dotEnclosure`. |
| [Inflated matrix product](Inflated/MatMul/README.md) | `intervalMatMul`, the product of a point matrix with a box of matrices by error inflation, with its magnitude and error matrices. |
| [Midpoint-radius product](Inflated/MidRad/README.md) | `midRadMul`, the product of two interval matrices in midpoint-radius form, with the midpoints and radii of its entries. |
| [Networks of affine maps and interval tanh](TanhNet/README.md) | `netOutward`, `netInflated`, and `netMidRad`, `L` layers of an outward-rounded affine map, an error-inflated affine map, or a midpoint-radius product followed by interval tanh, with a measurement of the widths through depth. |

Matrices use row-major flat arrays and `UInt64` dimensions.  Index and dimension arithmetic wraps
modulo `2^64`.  Missing entries read as zero.  Dot products accumulate left to right with a
separate multiplication and addition.  `linear32` adds its bias after the dot product.

The definitions determine the output lengths.  Binary64 `axpy` returns the length of `ys`, while binary32
`axpyArray32` returns the length of `x`.  Vector addition returns the first input's length.
Matrix products return the requested row count or the word product of their output dimensions.

Each family's `Compiled` module proves execution, allocation, and trap-free statements under the
verified compiler's premises.  These statements preserve floating-point operation order.

The master theorems in [`Float64/Master.lean`](Float64/Master.lean) and
[`Binary32/Master.lean`](Binary32/Master.lean) bound the rounding error of every export against
the exact real result, for a call of the compiled module.  For example, `dot_master` states that
`dot`, called on finite floats whose products have magnitudes summing to at most `2^1021`, returns
a finite float within `γ_n Σ |x_i y_i| + n / 2^1074` of the exact `Σ x_i y_i`, where
`γ_k = k / (2^53 - k)`.  `axpyArray32_master` and `matVec32_master` give the binary32 bounds for
`axpyArray32` and `matVec32`, with `γ_k = k / (2^24 - k)`.  Each family has a master theorem for
every function in the table above.

[The interval family](Interval/README.md) differs from the other two: its arrays must have equal
lengths and finite elements, which it checks before any arithmetic, and it returns an interval of
binary64 ends that contains the exact dot product of the weights with every point of a box of
inputs.  `intervalDot_master` states the inclusion of the exact range for an accepted result, the
status of invalid input, and acceptance with a bound on the distance of the ends from the exact
ends.  [The error-inflated family](Inflated/README.md) checks the same input and states the same
exact range, but sums the products with the selected ends rounded to nearest and widens both sums
by an error bound `E ≥ γ_n S̄ + n / 2^1074` that it computes with outward rounding from an upper
bound `S̄` of `Σᵢ |wᵢ| max(|loᵢ|, |hiᵢ|)`.  `dotEnclosure_master` states the inclusion, the status
of invalid input, acceptance up to `2^1021 (1 - 2^-20)`, rejection above `2^1021`, the premise of
`dot_bound`, and a bound on the distance of the ends from the exact ends.
`intervalAffineInflated` of [its affine subfamily](Inflated/Affine/README.md) applies that enclosure
to each row of a weight matrix, adds the bias outward, and takes the input, the result, and the
specification of `intervalAffine`.  `intervalMatMul` of [its matrix-product
subfamily](Inflated/MatMul/README.md) applies it to every row of a point matrix and every column
of a box of matrices in the layout of `matMul`, and returns the magnitude and error matrices that
certify each entry.  `midRadMul` of [its midpoint-radius subfamily](Inflated/MidRad/README.md)
multiplies two interval matrices: it converts each input interval to a midpoint and a radius, and
widens the midpoint product rounded to nearest by its error bound and by the complete uncertainty
expression `|μA| ρB + ρA (|μB| + ρB)`, rounded up.
[The channel contractions](Interval/Channel/README.md) apply the interval affine maps to boxes
stored channel first, interval `j` of box `k` at `j s + k`.
[The network family](TanhNet/README.md) composes `L` layers of `intervalAffine`,
`intervalAffineInflated`, or `midRadMul` with the interval tanh `tanhVal` of [the
jets](../Interval/Jets/README.md), proves that an accepted box contains the exact network output for
every input of the input box, and measures how the widths grow per layer on point inputs.

The [binary64 GPT](../../../Demos/Gpt/README.md) and [binary32 GPT](../../../Demos/Gpt32/README.md)
demos import these functions.
