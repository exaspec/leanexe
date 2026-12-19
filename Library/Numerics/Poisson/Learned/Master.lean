module

public import Library.Numerics.Poisson.Learned.Bound
public import Library.Numerics.Poisson.Comparison.Master
public import Verified.Master
public import LeanExe.Encoding.Spec.Validity

@[expose] public section

/-!
The master and call theorems of the learned operator's checker, and the facts of the compiled
module that a host needs: the complete list of its exports of every kind, the distinctness of their
names, the type of the entry, the absence of imports, the memory with its data segments, and the
readiness of the store in which the module starts.

`learnedPoisson_master` is the master theorem: the export `learnedPoisson`, called from a ready
store with room for the generated bound, returns without a trap a report that `LearnedSpec`
describes, a relation that names no definition of the program.  `learnedPoisson_call` states the
export's entry, the call as `Verified.CallSpec` with the Lean function `learnedPoisson`, which is
the program equation, and `LearnedCall` of that function's result for every argument that the
call's parameters represent.  The premises of both are those of `Verified.Master` and
`Verified.CallSpec`: a store that `Verified.Ready` states ready, which `learnedPoisson_initial`
gives for the store in which the module starts; arguments represented in memory and borrowed; and
`heap.Within` room for `compiled.learnedPoisson.bound`, which `learnedPoisson_room` gives for every
store whose `top` lies at most 3 GiB into memory under a cap of 65,535 pages.  The cap is a
property of the store that the host makes, and no theorem states that a host's store has it.
-/

namespace Library.Numerics.Poisson.Learned

open LeanExe.Pipeline

theorem learnedPoisson_export :
    ({ name := "learnedPoisson", funcIdx := 144 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- **The master theorem.**  The export `learnedPoisson`, called from a ready store on any
parameter words `P`, proposals `lo` and `up`, and sample count `N`, with room for its allocation
bound, returns without a trap a report `(status, node, B, E, R)` that `LearnedSpec` describes:
status 1 exactly for invalid input; zero words on statuses 1, 3, and 4; on status 4 the first
interior node whose comparison fails, and on status 3 node 0 or the first interior node with a
rejected interval, for arrays that enclose the forcing and the network's exact prediction; on
status 0 or 2 finite and nonnegative `B`, `E`, and `R` with `E + R / (8 m²) ≤ B`, arrays that
enclose the forcing and the prediction, satisfy the comparison inequalities, and lie within `E` and
`R`, and every solution of `-u'' = a` on `(0, 1)` with zero boundary values between the proposals
at the nodes and within `B` of the prediction on `[0, 1]`; and `50 B ≤ 1` exactly on status 0 and
`50 B > 1` on status 2.  Only status 1 has both directions here; `learnedPoisson_call` gives the
converses and the node of the program's own arrays. -/
theorem learnedPoisson_master :
    Verified.Master compiled.module compiled.tables "learnedPoisson" compiled.learnedPoisson.bound
      (fun _ : Array Float × Array Float × Array Float × UInt64 => True)
      (fun x r => LearnedSpec x.1 x.2.1 x.2.2.1 x.2.2.2 r) :=
  .of_trapFree compiled.learnedPoisson.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    learnedPoisson_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _⟩ _ =>
      (learnedPoisson_exact _ _ _ _
        (by have := Library.Numerics.Poisson.Comparison.size_of_borrowed h1; omega)
        (by have := Library.Numerics.Poisson.Comparison.size_of_borrowed h2; omega)
        (by have := Library.Numerics.Poisson.Comparison.size_of_borrowed h3; omega)).1

/-- **The call theorem.**  Function 144, the export `learnedPoisson`, called from a ready store
with borrowed arguments and room for its bound, returns without a trap the exact result
`learnedPoisson P lo up N` of the Lean function, raises `top` by at most the bound, keeps every
borrowed array and region of the heap, and leaves a ready store; that result meets `LearnedCall`
for every argument that the call's parameters represent, and for every vector of fewer than
`2^63` words.  `LearnedCall` contains `LearnedSpec`, both directions of statuses 3, 4, and 0 or 2
in terms of the program's failed steps `Fails` and the comparison checker's tests on the program's
own arrays `enclosures`, and, when no step fails, the report as `poissonCompare` of those arrays
and the proposals, with the comparison checker's relation `CompareSpec`. -/
theorem learnedPoisson_call :
    ({ name := "learnedPoisson", funcIdx := 144 } : Wasm.Export) ∈ compiled.module.exports ∧
    Verified.CallSpec compiled.module compiled.tables 144
        (fun x : Array Float × Array Float × Array Float × UInt64 =>
          learnedPoisson x.1 x.2.1 x.2.2.1 x.2.2.2) compiled.learnedPoisson.bound ∧
      (∀ (heap : Heap) (store : Wasm.Store Unit) (params : List Wasm.Value)
          (x : Array Float × Array Float × Array Float × UInt64), Represent.borrowed heap store params x →
          LearnedCall x.1 x.2.1 x.2.2.1 x.2.2.2 (learnedPoisson x.1 x.2.1 x.2.2.1 x.2.2.2)) ∧
      ∀ (P lo up : Array Float) (N : UInt64), P.size < 2 ^ 63 → lo.size < 2 ^ 63 →
        up.size < 2 ^ 63 → LearnedCall P lo up N (learnedPoisson P lo up N) :=
  ⟨learnedPoisson_export, (Verified.ImplementsTables.call compiled.learnedPoisson.trapFree
      compiled.tables (Verified.tables_at [0, 1] (by decide) rfl)).spec (fun _ _ _ h => h)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ => rfl),
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _⟩ => learnedPoisson_exact _ _ _ _
      (by have := Library.Numerics.Poisson.Comparison.size_of_borrowed h1; omega)
      (by have := Library.Numerics.Poisson.Comparison.size_of_borrowed h2; omega)
      (by have := Library.Numerics.Poisson.Comparison.size_of_borrowed h3; omega),
    fun P lo up N hP hlo hup => learnedPoisson_exact P lo up N hP hlo hup⟩

/-! ### The module -/

/-- The complete list of the module's exports of every kind, as `(kind, name, index)` with the
kinds 0 for functions, 3 for globals, and 2 for memories: the allocator's `alloc` and `release`,
the entry `learnedPoisson`, the counters `allocCount` and `freeCount`, and the memory. -/
theorem learnedPoisson_exports : Wasm.Encoding.Spec.exports compiled.module =
    [(0, "alloc", 0), (0, "release", 1), (0, "learnedPoisson", 144), (3, "allocCount", 2),
      (3, "freeCount", 3), (2, "memory", 0)] := by
  decide +kernel

theorem learnedPoisson_exports_nodup :
    ((Wasm.Encoding.Spec.exports compiled.module).map (·.2.1)).Nodup := by
  rw [learnedPoisson_exports]
  decide

/-- The module imports nothing, so function 144 is the module's own function 144. -/
theorem learnedPoisson_imports : compiled.module.imports = [] := by decide +kernel

/-- The entry takes the three arrays' addresses and `N` as `i64` values and returns the report's
status, node, `B`, `E`, and `R` as two `i64` and three `f64` values. -/
theorem learnedPoisson_type :
    (Wasm.Encoding.Spec.Validity.functionTypes compiled.module)[144]? =
      some { params := [.i64, .i64, .i64, .i64], results := [.i64, .i64, .f64, .f64, .f64] } := by
  decide +kernel

/-- The module's tables are the trigonometric tables of the sine and cosine. -/
theorem learnedPoisson_tables :
    compiled.tables = [Library.Numerics.Float64.Trig.invPi, Library.Numerics.Float64.Trig.halfPi] :=
  rfl

/-- The memory: 16 initial pages and at most 65,535, 32-bit addresses, and two active data segments
of the default memory at 4096 with 168 bytes and at 4264 with 24 bytes, within the initial pages;
`learnedPoisson_initial` states that the initial store holds each table of `learnedPoisson_tables`
at its address, which is the segments' content. -/
theorem learnedPoisson_memory :
    compiled.module.memory.map (·.pagesMin) = some 16 ∧
      compiled.module.memory.map (·.pagesMax) = some (some 65535) ∧
      compiled.module.memory.map (·.is64) = some false ∧
      compiled.module.memory.map (fun d => d.data.map (·.offset)) = some [some 4096, some 4264] ∧
      compiled.module.memory.map (fun d => d.data.map (·.bytes.length)) = some [168, 24] ∧
      compiled.module.memory.map (fun d => d.data.map (·.memIdx)) = some [0, 0] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The store in which the module starts is ready: the allocator's heap of `compiled.initial`
with `top` at 4,288, the cap of 65,535 pages, and each table at its address. -/
theorem learnedPoisson_initial :
    Verified.Ready compiled.module compiled.tables (Verified.initialHeap compiled.tables)
      (compiled.module.initialStore : Wasm.Store Unit) :=
  Verified.Ready.initial rfl compiled.initial

end Library.Numerics.Poisson.Learned
