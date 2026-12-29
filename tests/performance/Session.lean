import TestSupport.WordSession

open Wasm Verified LeanExe.Pipeline Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Reductions.Word

namespace Reuse

optimized_file opt Library.Numerics.Reductions.Word.compiled.module runtime "../../build/optimized/Oruntime/libwordreductions.wasm"

theorem file : ∃ m, Wasm.Encoding.decode opt.bytes = .ok m ∧
    Start m compiled.tables 536862201 ∧
    Reads m "sumArray" 2 (fun xs => xs.toList.sum) ∧
    Reads m "productArray" 3 (fun xs => xs.toList.prod) ∧
    Reads m "xorArray" 4 (fun xs => xs.toList.foldl (· ^^^ ·) 0) :=
  fileFor opt.file

theorem session : ∃ m, Wasm.Encoding.decode opt.bytes = .ok m ∧
    ∀ (env : HostEnv Unit) (xs : Array UInt64), xs.size ≤ 536862201 →
      Runs false env m 0 m.initialStore [.i64 (arrayBytes xs.size)] fun final out =>
        ∃ p : UInt64, out = [.i64 p] ∧ p.toNat = 4144 ∧
          ∀ n, Cycles m env p xs n (writeArray final p xs) :=
  sessionFor opt.file

#print axioms file
#print axioms session

end Reuse
