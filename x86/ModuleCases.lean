import DirectX86.Object
import LeanExe.Encoding
import Verified.Examples.WordCases
import Verified.Examples.Calls
import Verified.Examples.Select
import Verified.Examples.Loops
import Verified.Examples.Poly
import Verified.Examples.Mix
import Verified.Examples.Lets
import Verified.Examples.Arrays
import Verified.Examples.Floats
import Verified.Examples.Floats32

open Verified.Examples

def emitModule (root : System.FilePath) (name : String) (m : Wasm.Module) : IO Unit := do
  let wasm ← IO.ofExcept (Wasm.Encoding.encode m)
  IO.FS.writeBinFile (root / s!"{name}.wasm") wasm
  let obj ← IO.ofExcept (LeanExe.X86.Native.Object.compileObject wasm)
  IO.FS.writeBinFile (root / s!"{name}.o") obj
  IO.println s!"{name}: {m.funcs.length} functions, {obj.size} bytes"

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected output directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  emitModule root "poly" Poly.compiled.module
  emitModule root "calls" Calls.compiled.module
  emitModule root "select" Select.compiled.module
  emitModule root "mix" Mix.compiled.module
  emitModule root "lets" Lets.compiled.module
  emitModule root "loops" Loops.compiled.module
  emitModule root "arrays" Arrays.compiled.module
  emitModule root "floats" Floats.compiled.module
  emitModule root "floats32" Floats32.compiled.module
  IO.FS.withFile (root / "poly.txt") .write fun file => do
    for (a,b,c) in polyCases do
      file.putStrLn s!"poly {a} {b} {c} {Poly.poly a b c}"
  IO.FS.withFile (root / "calls.txt") .write fun file => do
    for x in callWords do
      file.putStrLn s!"sq {x} {Calls.sq x}"
      file.putStrLn s!"small {x} {if Calls.small x then 1 else 0}"
    for (x,y,z) in callCases do
      file.putStrLn s!"sumSq {x} {y} {Calls.sumSq x y}"
      file.putStrLn s!"pick {x} {y} {z} {Calls.pick x y z}"
  IO.FS.withFile (root / "select.txt") .write fun file => do
    for (x,y,z) in selectCases do
      file.putStrLn s!"median {x} {y} {z} {Select.median x y z}"
      file.putStrLn s!"clamp {x} {y} {z} {Select.clamp x y z}"
      file.putStrLn s!"inBand {x} {y} {z} {if Select.inBand x y z then 1 else 0}"
      for b in [false,true] do
        file.putStrLn s!"pickNe {x} {y} {if b then 1 else 0} {Select.pickNe x y b}"
  IO.FS.withFile (root / "mix.txt") .write fun file => do
    for (x,y,z) in mixCases do
      file.putStrLn s!"mix {x} {y} {z} {Mix.mix x y z}"
  IO.FS.withFile (root / "lets.txt") .write fun file => do
    for (x,y) in letsCases do
      file.putStrLn s!"scramble {x} {y} {Lets.scramble x y}"
  IO.FS.withFile (root / "loops.txt") .write fun file => do
    for n in counts do
      file.putStrLn s!"triangle {n} {Loops.triangle n}"
      file.putStrLn s!"fib {n} {Loops.fib n}"
      for x in [0,1,7,0xffffffffffffffff] do
        file.putStrLn s!"power {x} {n} {Loops.power x n}"
        file.putStrLn s!"collatz {x} {n} {Loops.collatz x n}"
        let (k,seen) := Loops.firstAbove x n
        file.putStrLn s!"firstAbove {x} {n} {k} {if seen then 1 else 0}"
        if n ≤ 100 then
          file.putStrLn s!"sumPowers {x} {n} {Loops.sumPowers x n}"
          file.putStrLn s!"grid {n} {x%8} {Loops.grid n (x%8)}"
  IO.FS.withFile (root / "floats.txt") .write fun file => do
    for n in counts do
      file.putStrLn s!"harmonic {n} {(Floats.harmonic n).toBits}"
    for x in ([-1.5, -0.0, 0.0, 2.25, 1e200] : List Float) do
      file.putStrLn s!"piecewise {x.toBits} {(0.0 : Float).toBits} {(1.0 : Float).toBits} {(Floats.piecewise x 0 1).toBits}"
      file.putStrLn s!"hypot {x.toBits} {(4.0 : Float).toBits} {(2.0 : Float).toBits} {(Floats.hypot x 4 2).toBits}"
  IO.FS.withFile (root / "floats32.txt") .write fun file => do
    for x in ([-1.5, -0.0, 0.0, 2.25, 1e20] : List Float32) do
      file.putStrLn s!"arithmetic {x.toBits} {(4.0 : Float32).toBits} {(2.0 : Float32).toBits} {(Floats32.arithmetic x 4 2).toBits}"
      file.putStrLn s!"hypot {x.toBits} {(4.0 : Float32).toBits} {(2.0 : Float32).toBits} {(Floats32.hypot x 4 2).toBits}"
