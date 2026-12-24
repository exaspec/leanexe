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

def advancedBytes := binary_file% "../../build/mem-advanced/drone.wasm"
def smallBytes := binary_file% "../../build/mem-smallest/drone.wasm"

set_option maxHeartbeats 1000000 in
theorem specialized : OptimizedFile compiled.module advancedBytes := by
  exact advancedFile (by decide +kernel) compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

-- The byte selector stops before duplicating the arithmetic sites.
set_option maxHeartbeats 1000000 in
theorem smallest : OptimizedFile compiled.module smallBytes := by
  exact rewrittenFile LeanExe.Optimization.prepare (by decide +kernel) compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

def inputBytes := binary_file% "../../build/mem-closed/ceilSqrt-source.wasm"

private theorem relate {bytes : ByteArray} (file : OptimizedFile compiled.module bytes) :
    LeanExe.Optimization.Encoded LeanExe.Optimization.Equivalent inputBytes bytes := by
  obtain ⟨m, decode, eq⟩ := file
  refine ⟨_, m, ?_, decode, eq⟩
  obtain ⟨bytes, locals⟩ := compiled.encoded
  exact Wasm.Encoding.decode_encode _ _ locals (encode_eq_of_encoding bytes (by decide +kernel))

theorem equivalent : LeanExe.Optimization.Encoded LeanExe.Optimization.Equivalent
    inputBytes outputBytes := relate file

theorem advancedEquivalent : LeanExe.Optimization.Encoded LeanExe.Optimization.Equivalent
    inputBytes advancedBytes := relate specialized

theorem smallEquivalent : LeanExe.Optimization.Encoded LeanExe.Optimization.Equivalent
    inputBytes smallBytes := relate smallest

def Computes (outputBytes : ByteArray) : Prop :=
    ∃ m, Wasm.Encoding.decode outputBytes = .ok m ∧
      ({name := "compute", funcIdx := 18} : Wasm.Export) ∈ m.exports ∧
      ImplementsA false m 18 compute
        (fun _ heap store => heap.Within store m 2251064)
        (fun _ heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + 2251064)

private theorem transfer {bytes : ByteArray} (file : OptimizedFile compiled.module bytes) :
    Computes bytes := by
  obtain ⟨m, decode, eq⟩ := file
  refine ⟨m, decode, ?_, ?_⟩
  · have exports := congrArg Wasm.Module.exports eq.metadata
    change m.exports = compiled.module.exports at exports
    rw [exports]
    decide +kernel
  · simp only [← eq.within]
    exact eq.heapEntry drone_trapFree

theorem compute_trapFree : Computes outputBytes := transfer file
theorem advanced_trapFree : Computes advancedBytes := transfer specialized
theorem small_trapFree : Computes smallBytes := transfer smallest

#print axioms advancedEquivalent
#print axioms advanced_trapFree
#print axioms smallEquivalent
#print axioms small_trapFree
#print axioms equivalent
#print axioms compute_trapFree

end OptimizedDrone
