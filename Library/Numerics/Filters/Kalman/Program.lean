module

public import Library.Numerics.Interval.Program

@[expose] public section

namespace Library.Numerics.Filters.Kalman

open Library.Numerics.Interval Library.Numerics.Bounds

/-- A successful estimate has two accepted enclosures. Status 1 is bad
input, 2 is arithmetic failure. A failure persists until a fresh start. -/
structure State where
  status : UInt64
  mean : Interval
  variance : Interval
  deriving Inhabited

def start (x p : Float) : State :=
  if finite x && finite p && 0.0 ≤ p then ⟨0, point x, point p⟩
  else ⟨1, rejected, rejected⟩

/-- Use two weights to avoid subtracting the old mean from itself in interval
arithmetic. The variance uses k*r, with the known nonnegative lower bound. -/
def step (s : State) (q r z : Float) : State :=
  if s.status == 0 then
    if finite q && 0.0 ≤ q && finite r && 0.0 < r && finite z then
      let a := add s.variance (point q)
      let p := clamp a 0.0 a.hi
      let d := add p (point r)
      let k := div p d
      let x := add (mul (div (point r) d) s.mean) (mul k (point z))
      let v := mul k (point r)
      let b := clamp v 0.0 v.hi
      if x.status == 0 && b.status == 0 then ⟨0, x, b⟩
      else ⟨2, rejected, rejected⟩
    else ⟨1, rejected, rejected⟩
  else s

/-- Process a block without resetting between samples. -/
def run (x p q r : Float) (zs : Array Float) : State :=
  zs.foldl (fun s z => step s q r z) (start x p)

end Library.Numerics.Filters.Kalman
