module

public import Library.Numerics.Fourier.Functional.Compiled
public import Library.Numerics.Fourier.Functional.Width
public import Verified.Master

@[expose] public section

/-!
The compiled export `layerFunctional` of `compiled.module`.

`layerFunctional_master` is the mathematical statement: called from a ready store on any twelve
words, the export returns without a trap, allocating nothing, an interval that satisfies
`LayerSpec`.  `layerFunctional_call` and `layerFunctional_callSpec` are the execution statements:
function 31 of the module, called from a ready store on the representation of an input, twelve f64
words, returns the representation of `layerFunctional x` itself, the words `(status, lo, hi)` of
type `(i64, f64, f64)`, keeps every borrowed array and every region of the heap, and leaves the
store ready; its premise is `True`, since the generated bound is 0 (`layerFunctional_bound`).
`fourierfunctional_interface` states the module's complete export list of every kind, its absent
imports, start function, tables, and data, its memory and globals, and the signature of the entry;
`fourierfunctional_initial` states that the store in which the module starts is ready; and
`fourierfunctional_binary` joins the encoding, the decoding, the validity of the binary and of the
module, and the complete export list.  `File.lean` connects the written file to these statements.
-/

namespace Library.Numerics.Fourier.Functional

open Wasm LeanExe.Pipeline LeanExe.Runtime

theorem layerFunctional_export :
    ({ name := "layerFunctional", funcIdx := 31 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The call allocates nothing. -/
theorem layerFunctional_bound (x : Input) : compiled.layerFunctional.bound x = 0 :=
  compiled.layerFunctional.bound_eq x

/-- **The exact call.**  Function 31, called from a ready store with the twelve words of `x`,
returns the words of `layerFunctional x` without a trap and raises `top` by at most the generated
bound, which is 0. -/
theorem layerFunctional_call :
    Verified.Call compiled.module compiled.tables 31 layerFunctional (fun _ _ _ => True)
      (fun x heap _ heap' _ => heap'.top.toNat ≤ heap.top.toNat + compiled.layerFunctional.bound x) :=
  Verified.ImplementsTables.call (.ofA compiled.layerFunctional.trapFree) compiled.tables nofun

/-- The exact call in the form of `Verified.CallSpec` with the room 0. -/
theorem layerFunctional_callSpec :
    Verified.CallSpec compiled.module compiled.tables 31 layerFunctional (fun _ => 0) :=
  layerFunctional_call.spec (fun _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by rwa [layerFunctional_bound] at h) (fun _ _ _ _ _ => rfl)

/-- **The export `layerFunctional`.**  Called from a ready store on any twelve words `x`, it
returns without a trap and without allocating an interval `R` with `LayerSpec x R`: status 0, 1,
or 3; status 3 exactly when a word is not finite or `zlo > zhi`; status 1 exactly when the input is
valid and the interval calculation rejects an operation, which happens only when
`scale > 2^880`; the ends `+0` on a failure; on success a valid input, finite ordered ends that
contain the ideal interval `[center - radius, center + radius]` and the functional of the layer of
every function integrable on `[0, 1]` with values in `[zlo, zhi]` at every point of `[0, 1]`; and
for valid input with `scale ≤ 2^880` acceptance with each end within `slack` of the ideal
interval. -/
theorem layerFunctional_master :
    Verified.Master compiled.module compiled.tables "layerFunctional" (fun _ => 0)
      (fun _ : Input => True) LayerSpec :=
  .of_trapFree (.ofA compiled.layerFunctional.trapFree) nofun layerFunctional_export
    (fun _ _ _ _ _ => trivial) (fun x _ _ _ _ h => by rwa [layerFunctional_bound] at h)
    fun _ _ _ x _ _ => layerFunctional_spec x

/-- The complete export list of every kind: the functions `alloc`, `release`, and
`layerFunctional`, the globals `allocCount` and `freeCount`, and the memory. -/
def exportList : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "layerFunctional", 31), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

/-- **The interface.**  The exports are `exportList`; the module imports nothing, has no start
function, no tables, and no element or data segments; its memory starts at 16 pages with at most
65,535 and 32-bit addresses; its four mutable globals start at 4,096, the allocator's top, and 0;
the program has no constant tables; and function 31 takes twelve f64 values and returns an i64 and
two f64 values. -/
theorem fourierfunctional_interface :
    Wasm.Encoding.Spec.exports compiled.module = exportList ∧
      compiled.module.imports = [] ∧ compiled.module.importedGlobals = [] ∧
      compiled.module.importedTables = [] ∧ compiled.module.importedMemories = [] ∧
      compiled.module.importedTags = [] ∧ compiled.module.startFunc = none ∧
      compiled.module.tables = [] ∧ compiled.module.elements = [] ∧
      compiled.module.memory.map (fun m => (m.pagesMin, m.pagesMax, m.data.length, m.is64)) =
        some (16, some 65535, 0, false) ∧
      compiled.module.globals.map (·.init) = [.i64 4096, .i64 0, .i64 0, .i64 0] ∧
      compiled.module.globals.map (·.isMut) = [true, true, true, true] ∧
      compiled.tables = [] ∧
      (compiled.module.funcs[31]?).map (fun f => (f.params, f.results)) =
        some (List.replicate 12 .f64, [.i64, .f64, .f64]) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [compiled.code_eq_31]
  decide +kernel

/-- **The initial store.**  The store in which the module starts, with the allocator's heap of the
program's tables, none, is ready: the premise of `layerFunctional_call` and of the master statement
holds for the first call. -/
theorem fourierfunctional_initial :
    Verified.Ready compiled.module compiled.tables (Verified.initialHeap compiled.tables)
      compiled.module.initialStore :=
  compiled.initial

/-- **The binary.**  The module encodes to bytes that decode to it, that encode it in the sense of
`Wasm.Encoding.Encodes`, and that form a valid WebAssembly binary; the module itself is valid and
has the complete export list `exportList`. -/
theorem fourierfunctional_binary :
    ∃ bytes, Wasm.Encoding.encode compiled.module = .ok bytes ∧
      Wasm.Encoding.decode bytes = .ok compiled.module ∧
      Wasm.Encoding.Encodes compiled.module bytes ∧ Wasm.Encoding.ValidBinary bytes ∧
      Wasm.Encoding.Spec.Validity.Module compiled.module ∧
      Wasm.Encoding.Spec.exports compiled.module = exportList := by
  obtain ⟨bytes, henc, hdec, -⟩ := compiled.bytes
  exact ⟨bytes, henc, hdec, Wasm.Encoding.encode_correct compiled.module bytes henc,
    Wasm.Encoding.encode_valid compiled.module bytes compiled.validity henc,
    compiled.validity, fourierfunctional_interface.1⟩

#print axioms layerFunctional_master
#print axioms layerFunctional_callSpec
#print axioms layerFunctional_call
#print axioms layerFunctional_bound
#print axioms fourierfunctional_interface
#print axioms fourierfunctional_binary
#print axioms fourierfunctional_initial

end Library.Numerics.Fourier.Functional
