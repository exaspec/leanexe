import LeanExe.Pipeline.FileBytes
import Verified.Examples.MemoryLoop
import Verified.Examples.Loops
import Demos.Drone.Verified
import Library.Numerics.Arithmetic.Gcd.Compiled

/-! Run after extraction. Each theorem reads the emitted file, checks its encoder
equality and gives an all-input scalar specification on the decoded module. -/

namespace MemoryFiles

open Verified.Memory LeanExe.Pipeline

set_option maxRecDepth 16384

#guard (inspect [.localGet 0, .constI64 1, .addI64]).isSome
#guard (inspect [.call 0]).isNone
#guard (inspect [.block 0 0 [.loop 0 0 [.memoryGrow]]]).isNone
#guard (inspect [.iff 0 0 [] [.globalGet 0]]).isNone
#guard (inspect [.iff 0 0 [.load8U 0] []]).isNone
#guard (inspect [.loop 0 0 [.br_if 1, .call 2]]).isNone

private def exampleModule := Verified.Examples.Loops.compiled.module

#guard (closeExport exampleModule "fib").isOk
#guard !(closeExport exampleModule "missing").isOk
#guard !(closeExport exampleModule "sumPowers").isOk
#guard !(closeExport { exampleModule with exports := exampleModule.exports ++ exampleModule.exports }
  "fib").isOk
#guard !(closeExport Verified.Examples.Literals.compiled.module "loop").isOk

private def literalSource := Verified.Examples.Literals.compiled.module

#guard (packLoop literalSource "loop").isOk
#guard !(packLoop literalSource "lookup").isOk
#guard !(packLoop { literalSource with memory := none } "loop").isOk
#guard !(packLoop { literalSource with globals := [] } "loop").isOk
#guard !(packLoop { literalSource with funcs := literalSource.funcs.set 1 (LeanExe.Runtime.allocFunction 0) }
  "loop").isOk
#guard Pack.word [65, 0, 255] == 0xff0041
#guard Pack.word [1, 2, 3, 4, 5, 6, 7, 255] == 0xff07060504030201

namespace Drone

open Demos.Drone.Verified

noncomputable def selected : Leaf compiled.module 6 :=
  ⟨compiled.code_6, rfl, compiled.code_eq_6, of_inspect (by decide +kernel)⟩

def file := binary_file% "../../build/mem-closed/ceilSqrt.wasm"

theorem correct : ClosedFile file "ceilSqrt" false
    Library.Numerics.Arithmetic.CeilSqrt.ceilSqrt := by
  refine selected.encoded "ceilSqrt" compiled.ceilSqrt.pure (by decide +kernel) ?_
  exact encode_eq_of_toList (by decide +kernel)

#print axioms correct

end Drone

namespace Euclid

open Library.Numerics.Arithmetic.Gcd

noncomputable def selected : Leaf compiled.module 2 :=
  ⟨compiled.code_2, rfl, compiled.code_eq_2, of_inspect (by decide +kernel)⟩

def file := binary_file% "../../build/mem-closed/gcd.wasm"

theorem correct : ClosedFile file "gcd" false
    (fun x : UInt64 × UInt64 => Library.Numerics.Arithmetic.Gcd.gcd x.1 x.2) := by
  refine selected.encoded "gcd" compiled.gcd.pure (by decide +kernel) ?_
  exact encode_eq_of_toList (by decide +kernel)

#print axioms correct

end Euclid

namespace Fibonacci

open Verified.Examples.Loops

noncomputable def selected : Leaf compiled.module 3 :=
  ⟨compiled.code_3, rfl, compiled.code_eq_3, of_inspect (by decide +kernel)⟩

def file := binary_file% "../../build/mem-closed/fib.wasm"

theorem correct : ClosedFile file "fib" false
    Verified.Examples.Loops.fib := by
  refine selected.encoded "fib" compiled.fib.pure (by decide +kernel) ?_
  exact encode_eq_of_toList (by decide +kernel)

#print axioms correct

end Fibonacci

namespace Literal

open Verified.Examples.MemoryLoop

def input := binary_file% "../../build/mem-closed/literals.wasm"
def file := binary_file% "../../build/mem-closed/loop.wasm"

set_option maxRecDepth 100000 in
theorem source_file :
    Wasm.Encoding.decode input = .ok Verified.Examples.Literals.compiled.module := by
  obtain ⟨encoded, locals⟩ := Verified.Examples.Literals.compiled.encoded
  refine Wasm.Encoding.decode_encode _ _ locals ?_
  exact encode_eq_of_encoding encoded (by decide +kernel)

#print axioms source_file

theorem correct : ClosedFile file "loop" false
    Verified.Examples.Literals.loop := by
  rw [← Verified.Examples.MemoryLoop.loop_eq]
  refine selected.encoded "loop" compiled.loop.pure (by decide +kernel) ?_
  exact encode_eq_of_toList (by decide +kernel)

#print axioms correct

end Literal

#print axioms Verified.Memory.closeExport_correct
#print axioms Verified.Memory.Pack.read_mod
#print axioms Verified.Memory.Pack.loop_eq
#print axioms Verified.Memory.packLoop_stages
#print axioms Verified.Memory.Leaf.run_area_eq
#print axioms Verified.Memory.Leaf.run_eq
#print axioms Verified.Memory.Leaf.encoded
#print axioms Verified.Examples.MemoryLoop.original_shape
#print axioms Verified.Examples.MemoryLoop.packed_shape
#print axioms Verified.Examples.MemoryLoop.loop_eq
#print axioms Verified.Examples.MemoryLoop.implements

end MemoryFiles
