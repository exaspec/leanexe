module

public import Library.Numerics.Interval.Crown.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the CROWN bound, and the case lines that native
Lean computes for them. -/

namespace Library.Numerics.Interval.Crown.Cases

open TestSupport.Host

/-- The weights and biases of a network of 2 inputs, 3 tanh neurons, and 1 output. -/
def W2 : List Float := [1.0, -1.0, 0.5, 1.0, -1.0, 0.25, 1.0, -1.0, 0.5]
def b2 : List Float := [0.0, 0.5, -0.25, 0.125]

/-- The weights and biases of a network of 2 inputs, two tanh layers of 2 neurons, and 1 output. -/
def W3 : List Float := [0.75, -1.5, 1.25, 0.5, -1.0, 2.0, 0.5, 1.5, 1.0, -0.75]
def b3 : List Float := [0.25, -0.5, 0.0, 0.125, -0.25]

/-- The inputs of `crownBound`: `W`, `b`, `ns`, `lo`, `hi`, `d₀`, `p₀`, `P`, and `K`.  The
difference `x - x` of two copies of an input, `tanh x - tanh x`, the network `W2` on two boxes and
with a constant and a negative coefficient, the network `W3`, one neuron with a false proposal and
with a certified one, `W2` with certified proposals, no inputs, an empty hidden layer, signed zeros
and the smallest subnormal, an overflowing weight, and invalid input: a single size, a size of
`2^16`, weights and biases of the wrong sizes, a NaN weight, an infinite constant, coefficients of
the wrong size, a box with `lo > hi`, proposals of the wrong size, and `K` of 0 and `2^16 + 1`. -/
def inputs : List (List Float × List Float × List UInt64 × List Float × List Float × Float ×
    List Float × List Float × UInt64) :=
  let P1 : List Float := [0.0, -1.0, 0.0, 1.0]
  [([1.0, 1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], 0.0, [1.0, -1.0], [], 1),
    ([1.0, 1.0, 1.0, 0.0, 0.0, 1.0], [0.0, 0.0, 0.0, 0.0], [1, 2, 2], [-1.0], [1.0], 0.0,
      [1.0, -1.0], [], 1),
    (W2, b2, [2, 3, 1], [-0.5, -0.5], [0.5, 0.5], 0.0, [1.0], [], 1),
    (W2, b2, [2, 3, 1], [-2.0, -2.0], [2.0, 2.0], 0.5, [-2.0], [], 1),
    (W3, b3, [2, 2, 2, 1], [-1.0, -0.5], [0.5, 1.0], 0.0, [1.0], [], 1),
    ([1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0, [1.0], [1.0, -0.5, 1.0, 0.0], 4),
    ([1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0, [1.0], P1, 4),
    (W2, b2, [2, 3, 1], [-0.5, -0.5], [0.5, 0.5], 0.0, [1.0], P1 ++ P1 ++ P1, 8),
    ([], [0.5], [0, 1], [], [], 0.25, [2.0], [], 1),
    ([], [0.5], [1, 0, 1], [-1.0], [1.0], 0.0, [3.0], [], 1),
    ([-0.0, 5e-324], [0.0, -0.0], [1, 1, 1], [-0.0], [5e-324], -0.0, [5e-324], [], 1),
    ([1e300, 1e300], [0.0, 0.0], [1, 1, 1], [-1e10], [1e10], 0.0, [1e300], [], 1),
    ([1.0], [0.0], [1], [0.0], [1.0], 0.0, [1.0], [], 1),
    ([1.0], [0.0], [1, 65536], [0.0], [1.0], 0.0, [1.0], [], 1),
    ([1.0, 1.0], [0.0], [1, 2], [0.25], [1.25], 0.0, [1.0, -1.0], [], 1),
    ([1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], 0.0, [1.0, -1.0], [], 1),
    ([nan, 1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], 0.0, [1.0, -1.0], [], 1),
    ([1.0, 1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], inf, [1.0, -1.0], [], 1),
    ([1.0, 1.0], [0.0, 0.0], [1, 2], [0.25], [1.25], 0.0, [1.0], [], 1),
    ([1.0, 1.0], [0.0, 0.0], [1, 2], [1.25], [0.25], 0.0, [1.0, -1.0], [], 1),
    ([1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0, [1.0], [0.0, -1.0, 0.0], 4),
    ([1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0, [1.0], P1, 0),
    ([1.0, 1.0], [0.0, 0.0], [1, 1, 1], [-1.0], [1.0], 0.0, [1.0], P1, 65537)]

/-- The case lines of the module `libcrown`. -/
def lines : IO Unit := do
  for (W, b, ns, lo, hi, d0, p0, P, K) in inputs do
    let r := crownBound W.toArray b.toArray ns.toArray lo.toArray hi.toArray d0 p0.toArray P.toArray K
    line "libcrown" "crownBound" "list:i64,f64,f64"
      [arrF W, arrF b, arrU ns, arrF lo, arrF hi, fl d0, arrF p0, arrF P, u K]
      s!"{r.status} {r.lo.toBits} {r.hi.toBits}"

end Library.Numerics.Interval.Crown.Cases
