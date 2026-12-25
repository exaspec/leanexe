module

public import TestSupport.ATC.Ground
public import Demos.ATC.ConflictProof

@[expose] public section

namespace TestSupport.ATC.Conflict

open Demos.ATC.Conflict

def motion (dLo dHi vLo vHi gLo gHi want : UInt64) : IO Unit :=
  verifyWords "atcConflict" "approach" [dLo, dHi, vLo, vHi, gLo, gHi] [want]
    [approach dLo dHi vLo vHi gLo gHi]

def orders (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ want : UInt64) : IO Unit :=
  verifyWords "atcConflict" "either" [a₀, a₁, b₀, b₁, c₀, c₁, d₀, d₁] [want]
    [either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁]

def cases : IO Unit := do
  motion 2000000 2000000 200 250 5000 8000 1
  motion 500000 600000 200 250 15000 35000 2
  motion 500000 600000 200 250 1000 3000 4
  motion 600000 500000 200 250 5000 8000 5
  motion 4294967296 4294967296 200 250 5000 8000 0
  verifyWords "atcConflict" "elapsed" [7, 7, 8, 8, 0] [1] [Demos.ATC.Vortex.elapsed 7 7 8 8 0]
  for (p, c, w) in ([(0, 2, 2), (0, 7, 3), (1, 1, 1), (1, 2, 4), (2, 2, 2), (3, 1, 3), (4, 4, 4),
      (1, 4, 4)] : List (UInt64 × UInt64 × UInt64)) do
    verifyWords "atcConflict" "reading" [p, c] [w] [reading p c]
  for c in ([0, 1] : List UInt64) do
    verifyWords "atcConflict" "start" [c] [if c = 1 then 1 else 3, 0] [(start c).1, (start c).2]
  for (w, i, c, j, r, k) in ([(1, 0, 2, 7, 2, 7), (2, 7, 4, 9, 2, 7), (4, 9, 3, 5, 3, 5),
      (1, 0, 1, 6, 1, 0)] : List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)) do
    verifyWords "atcConflict" "gather" [w, i, c, j] [r, k] [(gather w i c j).1, (gather w i c j).2]
  orders 20000 30000 10000 25000 5000 9000 10000 12000 1
  orders 20000 30000 5000 9000 20000 30000 5000 9000 2
  orders 20000 30000 25000 40000 5000 9000 8000 12000 4
  orders 30000 20000 0 1 0 1 0 1 5
  orders 0 10 10 20 30 40 0 5 1
  orders 0 11 10 20 30 40 0 5 4

end TestSupport.ATC.Conflict
