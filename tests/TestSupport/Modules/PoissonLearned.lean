module

public import Library.Numerics.Poisson.Learned.Program
public import TestSupport.Host
public import Lean.Data.Json

@[expose] public section

/-! The inputs of the verified compiler's cases of the learned operator's checker, and the case
lines that native Lean computes for them.  The stored operator's 1,177 words come from
`tests/poissonfno/companion.json` and the supplied proposals from `tests/poissonlearned/proposals.json`,
both read at run time from the repository root as hexadecimal floats, so the cases hold no copy of
either. -/

namespace Library.Numerics.Poisson.Learned.Cases

open TestSupport.Host

/-- A case: the parameter words, the proposals, and the sample count. -/
structure Case where
  P : List Float
  lo : List Float
  up : List Float
  N : UInt64

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- The binary64 number of a hexadecimal float as Python's `float.hex` writes it, normal or zero:
`[-]0x1.hhhhhhhhhhhhhp±e` or `[-]0x0.0p+0`. -/
def ofHex (s : String) : Float :=
  let cs := s.toList
  let neg := cs.head? == some '-'
  let cs := (if neg then cs.drop 1 else cs).drop 2
  let lead := cs.head?.getD '0'
  let rest := cs.drop 2
  let frac := rest.takeWhile (· != 'p')
  let ex := (rest.dropWhile (· != 'p')).drop 1
  let eabs := (ex.drop 1).foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
  let e : Int := if ex.head? == some '-' then -(eabs : Int) else (eabs : Int)
  let mant := frac.foldl (fun acc c => acc * 16 + hexDigit c) 0 * 16 ^ (13 - frac.length)
  let mag : Nat := if lead == '0' then mant else (e + 1023).toNat * 2 ^ 52 + mant
  Float.ofBits (UInt64.ofNat (mag + if neg then 2 ^ 63 else 0))

def strings (j : Lean.Json) : List String :=
  match j.getArr? with
  | .ok xs => xs.toList.filterMap fun x => (x.getStr?).toOption
  | .error _ => []

def readJson (path : String) : IO Lean.Json := do
  match Lean.Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- `x (1 - x)` at the nodes `i / m`, times `c`. -/
def bump (m : Nat) (c : Float) : List Float :=
  (List.range (m + 1)).map fun i => c * ((i * (m - i)).toUInt64.toFloat / (m * m).toUInt64.toFloat)

/-- Proposals `±x (1 - x)`, which satisfy both comparison inequalities for the forcing's bound 1.5. -/
def wide (m : Nat) : List Float × List Float := (bump m (-1.0), bump m 1.0)

/-- The zero network's words. -/
def zeros : List Float := List.replicate 1177 0.0

/-- The synthetic cases at `N = 32`: the zero network on one, two, and four cells; an interior
proposal of `U` below the solution and one of `L` above it; an overflowing proposal and an
overflowing weight; and invalid input of each kind. -/
def synthetic : List Case :=
  let (l1, u1) := wide 1
  let (l2, u2) := wide 2
  let (l4, u4) := wide 4
  [⟨zeros, l1, u1, 32⟩, ⟨zeros, l2, u2, 32⟩, ⟨zeros, l4, u4, 32⟩,
    ⟨zeros, l4, u4.set 2 0.0, 32⟩, ⟨zeros, l4.set 2 0.0, u4, 32⟩,
    ⟨zeros, l4, u4.set 1 1.7e308, 32⟩, ⟨zeros.set 0 1e300, l4, u4, 32⟩,
    ⟨zeros.take 1176, l4, u4, 32⟩, ⟨zeros ++ [0.0], l4, u4, 32⟩, ⟨zeros.set 7 (0.0 / 0.0), l4, u4, 32⟩,
    ⟨zeros, l4, u4.take 4, 32⟩, ⟨zeros, l4.take 4, u4.take 4, 32⟩, ⟨zeros, [], [], 32⟩,
    ⟨zeros, (List.replicate 513 0.0), (List.replicate 513 0.0), 32⟩, ⟨zeros, l4, u4, 16⟩,
    ⟨zeros, l4, u4, 48⟩, ⟨zeros, l4, u4, 4096⟩, ⟨zeros, l4.set 1 (1.0 / 0.0), u4, 32⟩,
    ⟨zeros, l4.set 2 0.5, u4, 32⟩, ⟨zeros, l4.set 0 0.25, u4, 32⟩, ⟨zeros, l4, u4.set 0 (-0.25), 32⟩,
    ⟨zeros, l4.set 4 0.25, u4, 32⟩, ⟨zeros, l4, u4.set 4 (-0.25), 32⟩]

/-- The stored operator with the supplied proposals at `N = 1024` on 64 and 128 cells, which the
separate exports answered with statuses 2 and 0, and at `N = 32` on 64 cells. -/
def stored : IO (List Case) := do
  let params := (strings ((← readJson "tests/poissonfno/companion.json").getObjValD "params")).map ofHex
  let rows ← match (← readJson "tests/poissonlearned/proposals.json").getArr? with
    | .ok xs => pure xs.toList
    | .error e => throw (IO.userError e)
  let pick (n m : Nat) : List Case :=
    rows.filterMap fun r =>
      if r.getObjValD "n" == Lean.Json.num n && r.getObjValD "m" == Lean.Json.num m then
        some ⟨params, (strings (r.getObjValD "lower")).map ofHex,
          (strings (r.getObjValD "upper")).map ofHex, n.toUInt64⟩
      else none
  pure (pick 1024 64 ++ pick 1024 128 ++ ((pick 1024 64).map fun c => { c with N := 32 }))

/-- The case lines of the module `libpoissonlearned`, with the three blocks of the host's arrays,
which the call leaves allocated. -/
def lines : IO Unit := do
  for c in (← stored) ++ synthetic do
    let r := learnedPoisson c.P.toArray c.lo.toArray c.up.toArray c.N
    line "libpoissonlearned" "learnedPoisson" "list:i64,i64,f64,f64,f64"
      [arrF c.P, arrF c.lo, arrF c.up, u c.N]
      s!"{r.status} {r.node} {r.bound.toBits} {r.nodal.toBits} {r.residual.toBits}|3"

end Library.Numerics.Poisson.Learned.Cases
