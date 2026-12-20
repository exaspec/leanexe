module

@[expose] public section

/-!
The parameter arrays of the learned-bias tests, of 1,177 words each.  `zeros` is the zero network
and `oneAt1167` sets the bias of channel 7 of the fifth layer to 1.  `earlyReject` holds a NaN at
word 0, which the lift's input check `paramsOk` rejects before any node or cell, so that the
coefficients have status 3 and the lifted field status 1.  It also holds a NaN at word 72, the
first spectral multiplier, which `validSpectral` rejects on the first cell, so that the Fourier step
has status 1 with empty arrays.  The fifth layer then reads default zeros, and the sixth and output
layers read the fifth layer's results, which keeps their evaluation by the kernel small.
`largest` is the largest finite binary64 word.
-/

namespace LearnedBias

/-- The zero network. -/
def zeros : Array Float := Array.replicate 1177 0.0

/-- Zeros with 1 at word 1167, the bias of channel 7 of the fifth layer. -/
def oneAt1167 : Array Float := zeros.set! 1167 1.0

/-- The quiet NaN `0x7FF8000000000000`. -/
def nan : Float := Float.ofBits 0x7FF8000000000000

/-- The largest finite binary64 value, `(2 - 2^-52) 2^1023`. -/
def largest : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- Zeros with a NaN at word 0 and at word 72, so that the coefficients, the lift, and the Fourier
step reject at once. -/
def earlyReject : Array Float := (zeros.set! 0 nan).set! 72 nan

theorem zeros_size : zeros.size = 1177 := by simp [zeros]

theorem oneAt1167_size : oneAt1167.size = 1177 := by simp [oneAt1167, zeros_size]

theorem earlyReject_size : earlyReject.size = 1177 := by simp [earlyReject, zeros_size]

end LearnedBias
