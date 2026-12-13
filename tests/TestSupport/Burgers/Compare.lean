module

public import Library.Numerics.Burgers.Budget

@[expose] public section

/-! Numerical experiments on the frozen unit-period, zero-source inputs only. There is no
soundness claim about either variant. The baseline exercises the same slab and cell functions
as the original program. See tests/burgers/compare.py for the input and the time shifts. -/

namespace TestSupport.Burgers.Compare

open Library.Numerics Library.Numerics.Burgers Library.Numerics.Interval
open Library.Numerics.Float64.Trig

/-- Sum one upper bound on the squared residual per cell, with weight 1/nx, and take
the square root. Keep the original maximum for the slope. -/
def spatial (nu : Float) (K n nx : UInt64) (v f : Array Float) (W T : Interval) :
    Interval × Float := Id.run do
  let mut sum := point 0.0
  let mut growth := 0.0
  for a in [:nx.toNat] do
    let X := Heat.cellI 1.0 nx a.toUInt64
    let B := cellBound invPi halfPi nu K n v f W X T
    let G := slopeI invPi halfPi K n v W X T
    if B.status != 0 || G.status != 0 then return (rejected, 0.0)
    sum := add sum (mul (point B.hi) (point B.hi))
    growth := fmax growth G.hi
  return (sqrt (div sum (point nx.toFloat)), growth)

def readWords (input : IO.FS.Stream) (count : Nat) : IO (Array UInt64) := do
  let line ← input.getLine
  let values ← (line.trimAscii.toString.splitOn " ").mapM fun s => do
    let some w := s.toNat? | throw (IO.userError "missing word")
    unless w < 2^64 do throw (IO.userError "invalid word")
    pure w.toUInt64
  unless values.length == count do throw (IO.userError "unexpected row length")
  return values.toArray

def compare (input : IO.FS.Stream) : IO Unit := do
  let words ← readWords input 7
  let nu := Float.ofBits words[0]!
  let horizon := Float.ofBits words[1]!
  let K := words[2]!
  let n := words[3]!
  let nx := words[4]!
  let nt := words[5]!
  unless budgetDimensions K n nx nt && budgetCost K n nx nt ≤ words[6]! do
    throw (IO.userError "outside baseline budget")
  let size := 2 * K.toNat * n.toNat
  let v := (← readWords input size).map Float.ofBits
  let f := Array.replicate size (0.0 : Float)
  let u := (← readWords input (2 * K.toNat)).map Float.ofBits
  let table := Float64.Exp.expTable
  let W := div (mul (point 2.0) piI) (point 1.0)
  let sq := sqrt (point 1.0)
  let D := div (point horizon) (point nt.toFloat)
  let initial := mul sq (initialSum K n v u)
  let mut base := (initial.status == 0, initial.hi, 0.0, 0.0)
  let mut shifted := initial
  let mut worst := initial.hi
  let mut weighted := initial
  for j in [:nt.toNat] do
    let T := Heat.cellI horizon nt j.toUInt64
    base := slabStep invPi halfPi table nu 1.0 K n nx v f W sq D T base
    let (resid, growth) := spatial nu K n nx v f W T
    let e := expIWith table (mul (point growth) D)
    weighted := mul e (add (point weighted.hi) (mul resid D))
    -- Each local polynomial uses its own rounded coefficients. Account for the jump at
    -- the left endpoint and the displacement from the original throughout the slab.
    let correction ← readWords input 2
    let localV := (← readWords input size).map Float.ofBits
    let start := add shifted (point (Float.ofBits correction[0]!))
    let sc := slabStep invPi halfPi table nu 1.0 K n nx localV f W sq D
      (Heat.cellI horizon nt 0) (start.status == 0, start.hi, 0.0, 0.0)
    shifted := point sc.2.1
    let corrected := add shifted (point (Float.ofBits correction[1]!))
    unless base.1 && weighted.status == 0 && sc.1 && corrected.status == 0 do
      throw (IO.userError "inconclusive interval operation")
    worst := fmax worst corrected.hi
  IO.println s!"{base.2.1.toBits} {weighted.hi.toBits} {worst.toBits}"

end TestSupport.Burgers.Compare

def main : IO Unit := do TestSupport.Burgers.Compare.compare (← IO.getStdin)
