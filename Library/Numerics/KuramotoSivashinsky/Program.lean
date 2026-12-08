module

public import Library.Numerics.Burgers.Program

@[expose] public section

/-!
A checker of trigonometric candidates for the Kuramoto–Sivashinsky equation
`u_t + u u_x + u_xx + u_xxxx = f` with period `L` in `x` on the times `[0, T]`.  A candidate `v`,
a source `f`, and initial data `u0` are given by coefficients in the layout of the Burgers
checker: with `ω = 2π/L`, `v(x, t) = Σ_{k<K} Σ_{j<n} (v[2k n + j] cos(k ω x) +
v[(2k + 1) n + j] sin(k ω x)) tʲ`, `f` likewise, and `u0(x) = Σ_{k<K} (u0[2k] cos(k ω x) +
u0[2k + 1] sin(k ω x))`.  On each cell of a mesh of one period and the times, the checker bounds
the residual `r = v_t + v v_x + v_xx + v_xxxx - f` by its mean-value form and `-v_x / 2` by an
interval, and it chains the slabs of times through the energy estimate with the rate
`λ = γ + 1/4`.  The series and the slope come from the Burgers checker; the derivatives of order
4 and 5 in `x` are those of order 0 and 1 times `(kω)⁴` term by term.
-/

namespace Library.Numerics.KuramotoSivashinsky

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Burgers (termI seriesI ipow slopeI initialSum)

/-- The checker's result: a status; `resid`, a bound on `(∫₀ᴸ r²)^(1/2)` at every time; `init`, a
bound on `(∫₀ᴸ (v(x, 0) - u0(x))²)^(1/2)`; `growth`, a bound with `-v_x ≤ 2 growth`; and `bound`,
a bound on `(∫₀ᴸ (v - u)²)^(1/2)` at every time.  Status 0: the bounds hold and `bound ≤ tol`;
2: the bounds hold and `bound > tol`; 1: invalid input; 3: valid input on which an interval
operation was rejected. -/
structure Result where
  status : UInt64
  resid : Float
  init : Float
  growth : Float
  bound : Float
  deriving Inhabited

/-- The input check: finite `L`, `T`, `tol` with `L` and `T` positive; `K` and `n` between 1 and
`2^12`; `nx` and `nt` between 1 and `2^16`; arrays of `2 K n`, `2 K n`, and `2 K` finite words. -/
def valid (len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float) : Bool :=
  finite len && finite horizon && finite tol && 0.0 < len && 0.0 < horizon && 1 ≤ K &&
    K ≤ 4096 && 1 ≤ n && n ≤ 4096 && 1 ≤ nx && nx ≤ 65536 && 1 ≤ nt && nt ≤ 65536 &&
    v.size.toUInt64 == 2 * K * n && f.size.toUInt64 == 2 * K * n && u0.size.toUInt64 == 2 * K &&
    Heat.allFinite v && Heat.allFinite f && Heat.allFinite u0

/-- Term `k` of the derivative of order `p + 4` in `x` and `q` in `t` of the series `c` over
`X × T`: `(kω)⁴` times term `k` of order `p`. -/
def termI4 (inv half : Array UInt64) (n : UInt64) (c : Array Float) (W X T : Interval)
    (p q k : UInt64) : Interval :=
  mul (ipow (mul (point k.toFloat) W) 4) (termI inv half n c W X T p q k)

/-- The derivative of order `p + 4` in `x` and `q` in `t` of the series `c` over `X × T`. -/
def seriesI4 (inv half : Array UInt64) (K n : UInt64) (c : Array Float) (W X T : Interval)
    (p q : UInt64) : Interval :=
  LeanExe.loop K (point 0.0) fun k acc => add acc (termI4 inv half n c W X T p q k)

/-- An interval of the residual `r = v_t + v v_x + v_xx + v_xxxx - f` on `X × T`. -/
def residualI (inv half : Array UInt64) (K n : UInt64) (v f : Array Float) (W X T : Interval) :
    Interval :=
  sub (add (add (add (seriesI inv half K n v W X T 0 1)
      (mul (seriesI inv half K n v W X T 0 0) (seriesI inv half K n v W X T 1 0)))
      (seriesI inv half K n v W X T 2 0)) (seriesI4 inv half K n v W X T 0 0))
    (seriesI inv half K n f W X T 0 0)

/-- An interval of `r_x = v_tx + v_x² + v v_xx + v_xxx + v_xxxxx - f_x` on `X × T`. -/
def residualXI (inv half : Array UInt64) (K n : UInt64) (v f : Array Float) (W X T : Interval) :
    Interval :=
  let vx := seriesI inv half K n v W X T 1 0
  sub (add (add (add (add (seriesI inv half K n v W X T 1 1) (mul vx vx))
      (mul (seriesI inv half K n v W X T 0 0) (seriesI inv half K n v W X T 2 0)))
      (seriesI inv half K n v W X T 3 0)) (seriesI4 inv half K n v W X T 1 0))
    (seriesI inv half K n f W X T 1 0)

/-- An interval of `r_t = v_tt + v_t v_x + v v_tx + v_txx + v_txxxx - f_t` on `X × T`. -/
def residualTI (inv half : Array UInt64) (K n : UInt64) (v f : Array Float) (W X T : Interval) :
    Interval :=
  sub (add (add (add (add (seriesI inv half K n v W X T 0 2)
      (mul (seriesI inv half K n v W X T 0 1) (seriesI inv half K n v W X T 1 0)))
      (mul (seriesI inv half K n v W X T 0 0) (seriesI inv half K n v W X T 1 1)))
      (seriesI inv half K n v W X T 2 1)) (seriesI4 inv half K n v W X T 0 1))
    (seriesI inv half K n f W X T 0 1)

/-- The bound on `|r|` over the cell `X × T` by the mean-value form
`|r(c)| + |x - c_x| sup |r_x| + |t - c_t| sup |r_t|` at the center `c` of the cell, as an
interval whose upper end is the bound. -/
def cellBound (inv half : Array UInt64) (K n : UInt64) (v f : Array Float) (W X T : Interval) :
    Interval :=
  let xc := Polynomial.center X
  let tc := Polynomial.center T
  let r0 := residualI inv half K n v f W (point xc) (point tc)
  let rx := reach X xc
  let rt := reach T tc
  if X.status == 0 && T.status == 0 && finite xc && finite tc && rx.status == 0 &&
      rt.status == 0 then
    add (abs r0) (add (mul (point rx.value) (abs (residualXI inv half K n v f W X T)))
      (mul (point rt.value) (abs (residualTI inv half K n v f W X T))))
  else rejected

/-- The scan of slab `T` over the `nx` cells of one period: a flag, the largest residual bound of
the cells, and the largest of 0 and the upper ends of `-v_x / 2`. -/
def slabScan (inv half : Array UInt64) (len : Float) (K n nx : UInt64) (v f : Array Float)
    (W T : Interval) : Bool × Float × Float :=
  LeanExe.loop nx (true, 0.0, 0.0) fun a s =>
    let X := Heat.cellI len nx a
    let B := cellBound inv half K n v f W X T
    let G := slopeI inv half K n v W X T
    if s.1 && B.status == 0 && G.status == 0 then (true, fmax s.2.1 B.hi, fmax s.2.2 G.hi)
    else (false, s.2.1, s.2.2)

/-- One slab of times `T` of the width `D`: the scan of its cells, the residual bound
`R = √L ε`, the rate `Λ ∋ γ + 1/4`, an enclosure `E` of `exp (Λ D)` from the table `etab` of
`exp`, and the error bound `E Q + R (E - 1)/Λ` at the slab's end, with the running maxima of `R`
and `γ`. -/
def slabStep (inv half etab : Array UInt64) (len : Float) (K n nx : UInt64) (v f : Array Float)
    (W sq D T : Interval) (s : Bool × Float × Float × Float) : Bool × Float × Float × Float :=
  let sc := slabScan inv half len K n nx v f W T
  let R := mul sq (point sc.2.1)
  let lam := add (point sc.2.2) (point 0.25)
  let E := expIWith etab (mul lam D)
  let Q := add (mul E (point s.2.1)) (div (mul R (sub E (point 1.0))) lam)
  if s.1 && sc.1 && R.status == 0 && E.status == 0 && Q.status == 0 then
    (true, Q.hi, fmax s.2.2.1 R.hi, fmax s.2.2.2 sc.2.2)
  else (false, s.2.1, s.2.2.1, s.2.2.2)

/-- The slabs of times in order, from the initial bound `Q0`. -/
def slabLoop (inv half etab : Array UInt64) (len horizon : Float) (K n nx nt : UInt64)
    (v f : Array Float) (W sq D Q0 : Interval) : Bool × Float × Float × Float :=
  LeanExe.loop nt (Q0.status == 0, Q0.hi, 0.0, 0.0) fun j s =>
    slabStep inv half etab len K n nx v f W sq D (Heat.cellI horizon nt j) s

/-- The checker with the tables of `sin`, `cos`, and `exp` as parameters. -/
def ksCheckWith (inv half etab : Array UInt64) (len horizon tol : Float) (K n nx nt : UInt64)
    (v f u0 : Array Float) : Result :=
  if valid len horizon tol K n nx nt v f u0 then
    let W := div (mul (point 2.0) piI) (point len)
    let sq := sqrt (point len)
    let D := div (point horizon) (point nt.toFloat)
    let Q0 := mul sq (initialSum K n v u0)
    let s := slabLoop inv half etab len horizon K n nx nt v f W sq D Q0
    if s.1 then
      if s.2.1 ≤ tol then ⟨0, s.2.2.1, Q0.hi, s.2.2.2, s.2.1⟩
      else ⟨2, s.2.2.1, Q0.hi, s.2.2.2, s.2.1⟩
    else ⟨3, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

/-- The checker. -/
def ksCheck (len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float) : Result :=
  ksCheckWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
    Library.Numerics.Float64.Exp.expTable len horizon tol K n nx nt v f u0

end Library.Numerics.KuramotoSivashinsky
