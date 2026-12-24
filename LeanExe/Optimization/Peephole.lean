module

public import LeanExe.Optimization.Arithmetic
public import LeanExe.Optimization.Shorten
public import LeanExe.Optimization.File
public import LeanExe.Optimization.Select

@[expose] public section

namespace LeanExe.Optimization

open Shorten

/-- Folding a constant test exposes a constant branch. Run these passes
before shortening other comparisons and eliminating reloads.
Each traversal may also be used on its own. -/
def compact : Rewrite :=
  Rewrite.thenDo (walk constants) <|
  Rewrite.thenDo (walk branches) <|
  Rewrite.thenDo (walk tests) <|
  walk locals

/-- Include power-of-two multiplication when targeting generic Wasm. -/
def simplify : Rewrite := Rewrite.thenDo compact (walk powers)

def peepholes : Pass Equivalent := bodyPass simplify

/-- Keep the original as a candidate. Some backends expand shifts to more
instructions than a multiply. -/
def byCost (cost : Cost) := leastCost cost [peepholes, bodyPass compact]

theorem peepholes_sound {m n : Wasm.Module} (h : peepholes.run m = .ok n) :
    Equivalent m n :=
  peepholes.sound h

theorem peepholes_file {input output : ByteArray} (h : peepholes.runFile input = .ok output) :
    Encoded Equivalent input output :=
  peepholes.file_sound h

end LeanExe.Optimization
