module

public import LeanExe.Optimization.Arithmetic
public import LeanExe.Optimization.Shorten
public import LeanExe.Optimization.File

@[expose] public section

namespace LeanExe.Optimization

open Shorten

/-- Folding a constant test exposes a constant branch. Run these passes
before shortening other comparisons, eliminating reloads and replacing
power-of-two multiplies. Each traversal may also be used on its own. -/
def simplify : Rewrite :=
  Rewrite.thenDo (walk constants) <|
  Rewrite.thenDo (walk branches) <|
  Rewrite.thenDo (walk tests) <|
  Rewrite.thenDo (walk locals) (walk powers)

def peepholes : Pass Equivalent := bodyPass simplify

theorem peepholes_sound {m n : Wasm.Module} (h : peepholes.run m = .ok n) :
    Equivalent m n :=
  peepholes.sound h

theorem peepholes_file {input output : ByteArray} (h : peepholes.runFile input = .ok output) :
    Encoded Equivalent input output :=
  peepholes.file_sound h

end LeanExe.Optimization
