module

public import Verified.Memory.Transfer
public import LeanExe.Pipeline.FileBytes
public import Demos.Drone.Verified

@[expose] public section

/-! The complete planner retains its heap bound, including calls across
all of its optimized functions. Check the file emitted by the CLI. -/

namespace OptimizedDrone

open LeanExe.Pipeline Verified.Memory Demos.Drone Demos.Drone.Verified

set_option maxRecDepth 100000

def outputBytes := binary_file% "../../build/mem-opt/drone.wasm"

theorem file : OptimizedFile compiled.module outputBytes := by
  exact optimizedFile (by decide +kernel) compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

def inputBytes := binary_file% "../../build/mem-closed/ceilSqrt-source.wasm"

theorem equivalent : LeanExe.Optimization.Encoded LeanExe.Optimization.Equivalent
    inputBytes outputBytes := by
  obtain ⟨m, decode, eq⟩ := file
  refine ⟨_, m, ?_, decode, eq⟩
  obtain ⟨bytes, locals⟩ := compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

theorem compute_trapFree :
    ∃ m, Wasm.Encoding.decode outputBytes = .ok m ∧
      ({name := "compute", funcIdx := 18} : Wasm.Export) ∈ m.exports ∧
      ImplementsA false m 18 compute
        (fun _ heap store => heap.Within store m 2251064)
        (fun _ heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + 2251064) := by
  obtain ⟨m, decode, eq⟩ := file
  refine ⟨m, decode, ?_, ?_⟩
  · have exports := congrArg Wasm.Module.exports eq.metadata
    change m.exports = compiled.module.exports at exports
    rw [exports]
    decide +kernel
  · simp only [← eq.within]
    exact eq.heapEntry drone_trapFree

#print axioms equivalent
#print axioms compute_trapFree

end OptimizedDrone
