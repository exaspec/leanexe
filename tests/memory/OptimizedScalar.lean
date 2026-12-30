module

public import Verified.Memory.Transfer
public import LeanExe.Pipeline.FileBytes
public import Verified.Examples.MemoryLoop
public import Verified.Examples.Loops
public import Demos.Drone.Verified
public import Library.Numerics.Arithmetic.Gcd.Compiled

@[expose] public section

namespace OptimizedScalar

open Verified.Memory LeanExe.Pipeline

set_option maxRecDepth 100000

/-- Transfer a relocated entry's contract and memory-free layout together. -/
theorem closed {α β : Type} [Scalar α] [Scalar β] {m : Wasm.Module} {i : Nat}
    (p : Leaf m i) (name : String) {aborts : Bool} {f : α → β}
    (source : ImplementsPureA aborts m i f) {bytes : ByteArray}
    (file : OptimizedFile (p.output name) bytes) : ClosedFile bytes name aborts f := by
  obtain ⟨n, decode, eq⟩ := file
  have size := congrArg List.length eq.frames
  simp only [List.length_map] at size
  refine ⟨n, decode, ?_, size, ?_, ?_, ?_, ?_, ?_, eq.pureEntry (p.implements name source)⟩
  · have h := congrArg Wasm.Module.exports eq.metadata; exact h
  · have h := congrArg Wasm.Module.imports eq.metadata; exact h
  · have h := congrArg Wasm.Module.globals eq.metadata; exact h
  · have h := congrArg Wasm.Module.memory eq.metadata; exact h
  · have h := congrArg Wasm.Module.extraMemories eq.metadata; exact h
  · have h := congrArg Wasm.Module.tables eq.metadata; exact h

namespace Drone

open Demos.Drone.Verified

noncomputable def selected : Leaf compiled.module 6 :=
  ⟨compiled.code_6, rfl, compiled.code_eq_6, of_inspect (by decide +kernel)⟩

def file := binary_file% "../../build/mem-opt/ceilSqrt.wasm"

theorem correct : ClosedFile file "ceilSqrt" false
    Library.Numerics.Arithmetic.CeilSqrt.ceilSqrt := by
  refine closed selected "ceilSqrt" compiled.ceilSqrt.pure ?_
  refine optimizedFile (by decide +kernel) (by decide +kernel) ?_
  exact encode_eq_of_toList (by decide +kernel)

#print axioms correct

end Drone

namespace Euclid

open Library.Numerics.Arithmetic.Gcd

noncomputable def selected : Leaf compiled.module 2 :=
  ⟨compiled.code_2, rfl, compiled.code_eq_2, of_inspect (by decide +kernel)⟩

def file := binary_file% "../../build/mem-opt/gcd.wasm"

theorem correct : ClosedFile file "gcd" false
    (fun x : UInt64 × UInt64 => Library.Numerics.Arithmetic.Gcd.gcd x.1 x.2) := by
  refine closed selected "gcd" compiled.gcd.pure ?_
  refine optimizedFile (by decide +kernel) (by decide +kernel) ?_
  exact encode_eq_of_toList (by decide +kernel)

#print axioms correct

end Euclid

namespace Fibonacci

open Verified.Examples.Loops

noncomputable def selected : Leaf compiled.module 3 :=
  ⟨compiled.code_3, rfl, compiled.code_eq_3, of_inspect (by decide +kernel)⟩

def file := binary_file% "../../build/mem-opt/fib.wasm"

theorem correct : ClosedFile file "fib" false
    Verified.Examples.Loops.fib := by
  refine closed selected "fib" compiled.fib.pure ?_
  refine optimizedFile (by decide +kernel) (by decide +kernel) ?_
  exact encode_eq_of_toList (by decide +kernel)

#print axioms correct

end Fibonacci

namespace Literal

open Verified.Examples.MemoryLoop

def file := binary_file% "../../build/mem-opt/loop.wasm"

theorem correct : ClosedFile file "loop" false
    Verified.Examples.Literals.loop := by
  rw [← Verified.Examples.MemoryLoop.loop_eq]
  refine closed selected "loop" compiled.loop.pure ?_
  refine optimizedFile (by decide +kernel) (by decide +kernel) ?_
  exact encode_eq_of_toList (by decide +kernel)

#print axioms correct

end Literal

end OptimizedScalar
