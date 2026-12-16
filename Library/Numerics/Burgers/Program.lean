module

public import Library.Numerics.Heat.Program
public import Library.Numerics.Interval.Functions
public import Library.Numerics.Interval.Elementary.Program
public import Library.Numerics.Polynomial.Program

@[expose] public section

/-!
A checker of trigonometric candidates for the viscous Burgers equation `u_t + u u_x - ν u_xx = f`
with period `L` in `x` on the times `[0, T]`.  A candidate `v`, a source `f`, and initial data `u0`
are given by coefficients: with `ω = 2π/L`, `v(x, t) = Σ_{k<K} Σ_{j<n} (v[2k n + j] cos(k ω x) +
v[(2k + 1) n + j] sin(k ω x)) tʲ`, `f` likewise, and `u0(x) = Σ_{k<K} (u0[2k] cos(k ω x) +
u0[2k + 1] sin(k ω x))`.  On each cell of a mesh of one period and the times, the checker bounds
the residual `r = v_t + v v_x - ν v_xx - f` by its mean-value form and `-v_x / 2` by an interval,
and it chains the slabs of times through the energy estimate.
-/

namespace Library.Numerics.Burgers

open Library.Numerics.Bounds Library.Numerics.Interval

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

/-- The input check: finite `ν`, `L`, `T`, `tol` with `ν`, `L`, and `T` positive; `K` and `n`
between 1 and `2^12`; `nx` and `nt` between 1 and `2^16`; arrays of `2 K n`, `2 K n`, and `2 K`
finite words. -/
def valid (nu len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float) : Bool :=
  if finite nu && finite len && finite horizon && finite tol && 0.0 < nu && 0.0 < len &&
      0.0 < horizon && 1 ≤ K && K ≤ 4096 && 1 ≤ n && n ≤ 4096 && 1 ≤ nx && nx ≤ 65536 &&
      1 ≤ nt && nt ≤ 65536 && v.size.toUInt64 == 2 * K * n && f.size.toUInt64 == 2 * K * n &&
      u0.size.toUInt64 == 2 * K then
    Heat.allFinite v && Heat.allFinite f && Heat.allFinite u0
  else false

/-- `j (j - 1) ⋯ (j - q + 1)` for `q ≤ 2`. -/
def dfac (j q : UInt64) : UInt64 := if q == 0 then 1 else if q == 1 then j else j * (j - 1)

/-- The coefficient of `tⁱ` in the `q`-th derivative in `t` of row `row`. -/
def tcoef (n : UInt64) (c : Array Float) (row q i : UInt64) : Interval :=
  mul (point c[(row * n + i + q).toNat]!) (point (dfac (i + q) q).toFloat)

/-- The `q`-th derivative in `t` of row `row`, `Σ_j c[row n + j] tʲ`, by Horner's rule over `T`. -/
def rowT (n : UInt64) (c : Array Float) (row q : UInt64) (T : Interval) : Interval :=
  if q < n then
    LeanExe.loop (n - q - 1) (tcoef n c row q (n - q - 1)) fun k acc =>
      add (mul T acc) (tcoef n c row q (n - q - 2 - k))
  else point 0.0

/-- `cos(θ + p π/2)` for `sn = false` and `sin(θ + p π/2)` for `sn = true`, from `C ∋ cos θ` and
`S ∋ sin θ`, for `p < 4`. -/
def phase (C S : Interval) (p : UInt64) (sn : Bool) : Interval :=
  if sn then
    if p == 0 then S else if p == 1 then C else if p == 2 then neg S else neg C
  else
    if p == 0 then C else if p == 1 then neg S else if p == 2 then neg C else S

/-- `A^p`. -/
def ipow (A : Interval) (p : UInt64) : Interval :=
  LeanExe.loop p (point 1.0) fun _ acc => mul acc A

/-- Term `k` of the derivative of order `p` in `x` and `q` in `t` of the series `c` over `X × T`,
with `W ∋ ω`. -/
def termI (inv half : Array UInt64) (n : UInt64) (c : Array Float) (W X T : Interval)
    (p q k : UInt64) : Interval :=
  let kw := mul (point k.toFloat) W
  let th := mul kw X
  let C := cosI inv half th
  let S := sinI inv half th
  mul (ipow kw p) (add (mul (rowT n c (2 * k) q T) (phase C S p false))
    (mul (rowT n c (2 * k + 1) q T) (phase C S p true)))

/-- The derivative of order `p` in `x` and `q` in `t` of the series `c` over `X × T`. -/
def seriesI (inv half : Array UInt64) (K n : UInt64) (c : Array Float) (W X T : Interval)
    (p q : UInt64) : Interval :=
  LeanExe.loop K (point 0.0) fun k acc => add acc (termI inv half n c W X T p q k)

/-- An interval of the residual `r = v_t + v v_x - ν v_xx - f` on `X × T`. -/
def residualI (inv half : Array UInt64) (nu : Float) (K n : UInt64) (v f : Array Float)
    (W X T : Interval) : Interval :=
  sub (sub (add (seriesI inv half K n v W X T 0 1)
    (mul (seriesI inv half K n v W X T 0 0) (seriesI inv half K n v W X T 1 0)))
    (mul (point nu) (seriesI inv half K n v W X T 2 0))) (seriesI inv half K n f W X T 0 0)

/-- An interval of `r_x = v_tx + v_x² + v v_xx - ν v_xxx - f_x` on `X × T`. -/
def residualXI (inv half : Array UInt64) (nu : Float) (K n : UInt64) (v f : Array Float)
    (W X T vx : Interval) : Interval :=
  sub (sub (add (add (seriesI inv half K n v W X T 1 1) (mul vx vx))
    (mul (seriesI inv half K n v W X T 0 0) (seriesI inv half K n v W X T 2 0)))
    (mul (point nu) (seriesI inv half K n v W X T 3 0))) (seriesI inv half K n f W X T 1 0)

/-- An interval of `r_t = v_tt + v_t v_x + v v_tx - ν v_txx - f_t` on `X × T`. -/
def residualTI (inv half : Array UInt64) (nu : Float) (K n : UInt64) (v f : Array Float)
    (W X T vx : Interval) : Interval :=
  sub (sub (add (add (seriesI inv half K n v W X T 0 2)
    (mul (seriesI inv half K n v W X T 0 1) vx))
    (mul (seriesI inv half K n v W X T 0 0) (seriesI inv half K n v W X T 1 1)))
    (mul (point nu) (seriesI inv half K n v W X T 2 1))) (seriesI inv half K n f W X T 0 1)

/-- The bound on `|r|` over the cell `X × T` by the mean-value form
`|r(c)| + |x - c_x| sup |r_x| + |t - c_t| sup |r_t|` at the center `c` of the cell, as an
interval whose upper end is the bound. -/
def cellBound (inv half : Array UInt64) (nu : Float) (K n : UInt64) (v f : Array Float)
    (W X T vx : Interval) : Interval :=
  let xc := Polynomial.center X
  let tc := Polynomial.center T
  let r0 := residualI inv half nu K n v f W (point xc) (point tc)
  let rx := reach X xc
  let rt := reach T tc
  if X.status == 0 && T.status == 0 && finite xc && finite tc && rx.status == 0 &&
      rt.status == 0 then
    add (abs r0) (add (mul (point rx.value) (abs (residualXI inv half nu K n v f W X T vx)))
      (mul (point rt.value) (abs (residualTI inv half nu K n v f W X T vx))))
  else rejected

/-- An interval of `-v_x / 2` on `X × T`. -/
def slopeI (inv half : Array UInt64) (K n : UInt64) (v : Array Float) (W X T : Interval) :
    Interval :=
  mul (neg (seriesI inv half K n v W X T 1 0)) (point 0.5)

/-- Both residual derivatives and the slope use the same enclosure of `v_x` on the cell. -/
def cellBounds (inv half : Array UInt64) (nu : Float) (K n : UInt64) (v f : Array Float)
    (W X T : Interval) : Interval × Interval :=
  let vx := seriesI inv half K n v W X T 1 0
  (cellBound inv half nu K n v f W X T vx, mul (neg vx) (point 0.5))

/-- The scan of slab `T` over the `nx` cells of one period: a flag, the largest residual bound of
the cells, and the largest of 0 and the upper ends of `-v_x / 2`. -/
def slabScan (inv half : Array UInt64) (nu len : Float) (K n nx : UInt64) (v f : Array Float)
    (W T : Interval) : Bool × Float × Float :=
  LeanExe.loop nx (true, 0.0, 0.0) fun a s =>
    let X := Heat.cellI len nx a
    let (B, G) := cellBounds inv half nu K n v f W X T
    if s.1 && B.status == 0 && G.status == 0 then (true, fmax s.2.1 B.hi, fmax s.2.2 G.hi)
    else (false, s.2.1, s.2.2)

/-- `Σ_k (|v_k,0 - u0_k| + |v'_k,0 - u0'_k|)` over the coefficients of `t⁰`. -/
def initialSum (K n : UInt64) (v u0 : Array Float) : Interval :=
  LeanExe.loop K (point 0.0) fun k acc =>
    add acc (add (abs (sub (point v[(2 * k * n).toNat]!) (point u0[(2 * k).toNat]!)))
      (abs (sub (point v[((2 * k + 1) * n).toNat]!) (point u0[(2 * k + 1).toNat]!))))

/-- One slab of times `T` of the width `D`: the scan of its cells, the residual bound
`R = √L ε`, an enclosure `E` of `exp (γ D)` from the table `etab` of `exp`, and the error bound
`E (Q + R D)` at the slab's end, with the running maxima of `R` and `γ`. -/
def slabStep (inv half etab : Array UInt64) (nu len : Float) (K n nx : UInt64)
    (v f : Array Float) (W sq D T : Interval) (s : Bool × Float × Float × Float) :
    Bool × Float × Float × Float :=
  let sc := slabScan inv half nu len K n nx v f W T
  let R := mul sq (point sc.2.1)
  let E := expIWith etab (mul (point sc.2.2) D)
  let Q := mul E (add (point s.2.1) (mul R D))
  if s.1 && sc.1 && R.status == 0 && E.status == 0 && Q.status == 0 then
    (true, Q.hi, fmax s.2.2.1 R.hi, fmax s.2.2.2 sc.2.2)
  else (false, s.2.1, s.2.2.1, s.2.2.2)

/-- The slabs of times in order, from the initial bound `Q0`. -/
def slabLoop (inv half etab : Array UInt64) (nu len horizon : Float) (K n nx nt : UInt64)
    (v f : Array Float) (W sq D Q0 : Interval) : Bool × Float × Float × Float :=
  LeanExe.loop nt (Q0.status == 0, Q0.hi, 0.0, 0.0) fun j s =>
    slabStep inv half etab nu len K n nx v f W sq D (Heat.cellI horizon nt j) s

/-- The checker with the tables of `sin`, `cos`, and `exp` as parameters. -/
def burgersCheckWith (inv half etab : Array UInt64) (nu len horizon tol : Float)
    (K n nx nt : UInt64) (v f u0 : Array Float) : Result :=
  if valid nu len horizon tol K n nx nt v f u0 then
    let W := div (mul (point 2.0) piI) (point len)
    let sq := sqrt (point len)
    let D := div (point horizon) (point nt.toFloat)
    let Q0 := mul sq (initialSum K n v u0)
    let s := slabLoop inv half etab nu len horizon K n nx nt v f W sq D Q0
    if s.1 then
      if s.2.1 ≤ tol then ⟨0, s.2.2.1, Q0.hi, s.2.2.2, s.2.1⟩
      else ⟨2, s.2.2.1, Q0.hi, s.2.2.2, s.2.1⟩
    else ⟨3, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

/-- The checker. -/
def burgersCheck (nu len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float) :
    Result :=
  burgersCheckWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
    Library.Numerics.Float64.Exp.expTable nu len horizon tol K n nx nt v f u0

end Library.Numerics.Burgers
