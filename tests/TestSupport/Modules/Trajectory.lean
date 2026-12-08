module

public import Library.Numerics.Trajectory.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the trajectory checker, and the case lines that
native Lean computes for them.  The candidates come from a Taylor integrator in binary64: on each
segment, the coefficients of the series of the solution from the end value of the previous
segment, `a₀ = y` and `a_{j+1} = [F(p)]_j / (j + 1)`, with `n` coefficients. -/

namespace Library.Numerics.Trajectory.Cases

open TestSupport.Host

/-- The product of two coefficient arrays truncated to `m` coefficients. -/
def mulTrunc (a b : Array Float) (m : Nat) : Array Float :=
  (Array.range m).map fun j =>
    (List.range (j + 1)).foldl (fun acc i => acc + a.getD i 0.0 * b.getD (j - i) 0.0) 0.0

/-- `F(p)` truncated to `m` coefficients, by Horner's rule. -/
def composeTrunc (f p : Array Float) (m : Nat) : Array Float :=
  f.foldr (fun fi q => (mulTrunc q p m).modify 0 (· + fi)) (Array.replicate m 0.0)

/-- The first `n` Taylor coefficients of the solution of `u' = F(u)` from `y`. -/
def taylor (f : Array Float) (y : Float) (n : Nat) : Array Float :=
  (List.range (n - 1)).foldl (fun a j =>
    a.push ((composeTrunc f a (j + 1))[j]! / (j + 1).toFloat)) #[y]

/-- The value of the coefficients `a` at `x` by Horner's rule. -/
def evalAt (a : Array Float) (x : Float) : Float := a.foldr (fun c acc => acc * x + c) 0.0

/-- `S` segments of `n` coefficients over steps of `h` from `u0`. -/
def candidate (f : List Float) (u0 h : Float) (n S : Nat) : List Float :=
  ((List.range S).foldl (fun (st : Float × Array Float) _ =>
    let a := taylor f.toArray st.1 n
    (evalAt a h, st.2 ++ a)) (u0, #[])).2.toList

def decayF : List Float := [0.0, -1.0]
def logisticF : List Float := [0.0, 1.0, -1.0]
def riccatiF : List Float := [1.0, 0.0, 1.0]

/-- The tube radius of most cases, `2^-10`. -/
def rad : Float := 1.0 / 1024.0

/-- The doubles next to `x` below and above. -/
def below (x : Float) : Float := Float.ofBits (x.toBits - 1)
def above (x : Float) : Float := Float.ofBits (x.toBits + 1)

structure Input where
  f : List Float
  c : List Float
  n : UInt64
  h : Float
  lo : Float
  hi : Float
  rad : Float

/-- The logistic candidate from `1/8` on eight segments of `1/4`. -/
def logistic8 : List Float := candidate logisticF 0.125 0.25 12 8

/-- The cases: the logistic equation from a point and from the two doubles around `0.1`, over 2
and 10 time units; exponential decay; the Riccati equation up to `t = 1.5`, near its pole at
`π/2`; the field 0; constant segments; a perturbed coefficient; an initial interval of signed
zeros; a subnormal radius and step; an overflowing field; and malformed inputs of each kind. -/
def inputs : List Input :=
  [⟨logisticF, logistic8, 12, 0.25, 0.125, 0.125, rad⟩,
   ⟨logisticF, candidate logisticF 0.1 0.25 12 8, 12, 0.25, below 0.1, above 0.1, rad⟩,
   ⟨logisticF, candidate logisticF 0.125 0.25 12 40, 12, 0.25, 0.125, 0.125, rad⟩,
   ⟨decayF, candidate decayF 1.0 0.5 14 8, 14, 0.5, 1.0, 1.0, rad⟩,
   ⟨riccatiF, candidate riccatiF 0.0 0.125 12 12, 12, 0.125, 0.0, 0.0, rad⟩,
   ⟨[], [2.0, 2.0, 2.0], 1, 1.0, 2.0, 2.0, rad⟩,
   ⟨decayF, candidate decayF 1.0 0.5 1 4, 1, 0.5, 1.0, 1.0, rad⟩,
   ⟨logisticF, logistic8.set 30 (logistic8[30]! * 1.001), 12, 0.25, 0.125, 0.125, rad⟩,
   ⟨decayF, candidate decayF 0.0 0.5 6 4, 6, 0.5, -0.0, 0.0, rad⟩,
   ⟨logisticF, logistic8, 12, 0.25, 0.125, 0.125, 5e-324⟩,
   ⟨decayF, candidate decayF 1.0 5e-324 4 2, 4, 5e-324, 1.0, 1.0, rad⟩,
   ⟨[0.0, 1e300, -1e300], logistic8, 12, 0.25, 0.125, 0.125, rad⟩,
   ⟨logisticF, logistic8, 0, 0.25, 0.125, 0.125, rad⟩,
   ⟨logisticF, [], 12, 0.25, 0.125, 0.125, rad⟩,
   ⟨logisticF, logistic8.take 13, 12, 0.25, 0.125, 0.125, rad⟩,
   ⟨[0.0, nan, -1.0], logistic8, 12, 0.25, 0.125, 0.125, rad⟩,
   ⟨logisticF, logistic8.set 5 inf, 12, 0.25, 0.125, 0.125, rad⟩,
   ⟨logisticF, logistic8, 12, 0.0, 0.125, 0.125, rad⟩,
   ⟨logisticF, logistic8, 12, -0.25, 0.125, 0.125, rad⟩,
   ⟨logisticF, logistic8, 12, nan, 0.125, 0.125, rad⟩,
   ⟨logisticF, logistic8, 12, inf, 0.125, 0.125, rad⟩,
   ⟨logisticF, logistic8, 12, 0.25, nan, 0.125, rad⟩,
   ⟨logisticF, logistic8, 12, 0.25, 0.125, -inf, rad⟩,
   ⟨logisticF, logistic8, 12, 0.25, 0.2, 0.1, rad⟩,
   ⟨logisticF, logistic8, 12, 0.25, 0.125, 0.125, 0.0⟩,
   ⟨logisticF, logistic8, 12, 0.25, 0.125, 0.125, -rad⟩,
   ⟨logisticF, logistic8, 12, 0.25, 0.125, 0.125, inf⟩]

/-- The case lines of the module `trajectory`. -/
def lines : IO Unit := do
  for x in inputs do
    let r := certify x.f.toArray x.c.toArray x.n x.h x.lo x.hi x.rad
    line "trajectory" "certify" "list:i64,array-u64"
      [arrF x.f, arrF x.c, u x.n, fl x.h, fl x.lo, fl x.hi, fl x.rad]
      s!"{r.1} [{", ".intercalate (r.2.toList.map fun e => toString e.toBits)}]|3"

end Library.Numerics.Trajectory.Cases
