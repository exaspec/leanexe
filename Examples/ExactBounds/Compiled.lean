module

public import Examples.ExactBounds.Proof
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity
public import LeanExe.Encoding.Correctness

@[expose] public section

/-!
The verified compiler's module of `reluBounds` and `lipschitzRange`, functions 2 and 3 and the
exports of those names.  The generated `compiled.reluBounds.pure` and
`compiled.lipschitzRange.pure` state that each function, from every store, returns without a trap
the value of its Lean definition and leaves the store unchanged.  `compiled.validity`, which
`Verified.Wasi.Reflect.emitValidity` proves as it does for the WASI commands, states that the module
is valid WebAssembly: every function body type-checks, and the exports of every kind have distinct
names.  `reluBounds_correct` and
`lipschitzRange_correct` compose them with `reluBounds_eq`, `lipschitzRange_eq`, and the meanings
of the results, `reluStatus_spec` and `rangeResult_spec`.

A run's lists of arguments and results hold the values in the reverse of their order in the
function's WebAssembly type, as a stack does, so the statements write each list as the reverse of
the list in the order of the type: `l, u, a, b, c, d` and `a, b, h, m` for the arguments, and
`status, lo, hi` for the three results of `lipschitzRange`.
-/

namespace Examples.ExactBounds

open Wasm LeanExe.Pipeline

verified_compile compiled := [reluBounds, lipschitzRange]

run_cmd Verified.Wasi.Reflect.emitValidity `compiled ``Examples.ExactBounds.compiled.module

theorem reluBounds_export :
    ({ name := "reluBounds", funcIdx := 2 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem lipschitzRange_export :
    ({ name := "lipschitzRange", funcIdx := 3 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The module has no function imports and no data segment.  The exports that
`Wasm.Encoding.Spec.exports` lists, as `(kind, name, index)` with the binary format's kinds 0 for
a function, 2 for a memory, and 3 for a global, are the functions `alloc`, `release`,
`reluBounds`, and `lipschitzRange` at indices 0, 1, 2, and 3, the globals `allocCount` and
`freeCount` at indices 2 and 3, and the memory `memory` at index 0.  Without imports,
`funcs[k]` is function `k`: function 2 takes six `i64` values and returns one `i64` value, and
function 3 takes four `i64` values and returns three `i64` values. -/
theorem interface :
    compiled.module.imports = [] ∧ Wasm.Encoding.Spec.dataSegments compiled.module = [] ∧
      Wasm.Encoding.Spec.exports compiled.module =
        [(0, "alloc", 0), (0, "release", 1), (0, "reluBounds", 2), (0, "lipschitzRange", 3),
          (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)] ∧
      (compiled.module.funcs[2]?.map fun f => (f.params, f.results)) =
        some (List.replicate 6 .i64, [.i64]) ∧
      (compiled.module.funcs[3]?.map fun f => (f.params, f.results)) =
        some (List.replicate 4 .i64, List.replicate 3 .i64) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [compiled.code_eq_2]
    decide +kernel
  · rw [compiled.code_eq_3]
    decide +kernel

/-- The final store and results of a call of `reluBounds` on the words `l`, `u`, `a`, `b`, `c`,
and `d` from `store`: the store is unchanged, and `values` is `[.i64 s]`, where the status `s` is
3 exactly when the input is malformed (some word has nonzero high 32 bits, or `val l > val u`), 0
exactly when it is well formed and `ReluClaim` holds, `val a * x + val b ≤ max 0 x ≤
val c * x + val d` at every real `x` in `[val l, val u]`, and 2 exactly when it is well formed
and `ReluClaim` fails. -/
def ReluOutcome (store : Store Unit) (l u a b c d : UInt64) (final : Store Unit)
    (values : List Value) : Prop :=
  final = store ∧ ∃ s : UInt64, values = [.i64 s] ∧
    (s = 3 ↔ ¬ReluWellFormed l u a b c d) ∧
    (s = 0 ↔ ReluWellFormed l u a b c d ∧ ReluClaim l u a b c d) ∧
    (s = 2 ↔ ReluWellFormed l u a b c d ∧ ¬ReluClaim l u a b c d)

/-- The final store and results of a call of `lipschitzRange` on the words `a`, `b`, `h`, and `m`
from `store`: the store is unchanged, and `values` is `[.i64 hi, .i64 lo, .i64 s]`, top of the
stack first, so the function returns the status `s`, `lo`, and `hi` in that order.  The status is
3 exactly when the input is malformed (some word has nonzero high 32 bits, or `val h` or `val m`
is negative), 2 exactly when it is well formed and not `Compatible`, so that no function takes
the value `val a` at 0 and `val b` at `val h` with the Lipschitz bound `val m` on `[0, val h]`,
and 0 exactly when it is well formed and `Compatible`.  When the status is not 0, `lo` and `hi`
are 0.  When it is 0, the two's complement values of `lo` and `hi` are `lowerNum a b h m` and
`upperNum a b h m`; these divided by `2^33` are `lowerEnd` and `upperEnd` of `val a`, `val b`,
`val h`, and `val m`, the least and the greatest elements of `Values`, the values at points of
`[0, val h]` of the `Admissible` functions. -/
def RangeOutcome (store : Store Unit) (a b h m : UInt64) (final : Store Unit)
    (values : List Value) : Prop :=
  final = store ∧ ∃ s lo hi : UInt64, values = [.i64 s, .i64 lo, .i64 hi].reverse ∧
    (s = 3 ↔ ¬RangeWellFormed a b h m) ∧
    (s = 2 ↔ RangeWellFormed a b h m ∧ ¬Compatible a b h m) ∧
    (s = 0 ↔ RangeWellFormed a b h m ∧ Compatible a b h m) ∧
    (s ≠ 0 → lo = 0 ∧ hi = 0) ∧
    (s = 0 →
      lo.toInt64.toInt = lowerNum a b h m ∧ hi.toInt64.toInt = upperNum a b h m ∧
      (lo.toInt64.toInt : ℝ) / 2 ^ 33 = lowerEnd (val a) (val b) (val h) (val m) ∧
      (hi.toInt64.toInt : ℝ) / 2 ^ 33 = upperEnd (val a) (val b) (val h) (val m) ∧
      IsLeast (Values (val a) (val b) (val h) (val m)) (lowerEnd (val a) (val b) (val h) (val m)) ∧
      IsGreatest (Values (val a) (val b) (val h) (val m))
        (upperEnd (val a) (val b) (val h) (val m)))

/-- Function 2, the export `reluBounds`, called from any store with any six words, returns without
a trap the status of the claim and leaves the store unchanged. -/
theorem reluBounds_correct (env : HostEnv Unit) (store : Store Unit) (l u a b c d : UInt64) :
    Runs false env compiled.module 2 store [.i64 l, .i64 u, .i64 a, .i64 b, .i64 c, .i64 d].reverse
      (ReluOutcome store l u a b c d) :=
  (compiled.reluBounds.pure env store (l, u, a, b, c, d)).mono fun _ values ⟨hs, hv⟩ => by
    refine ⟨hs, reluStatus l u a b c d, ?_, reluStatus_spec l u a b c d⟩
    rw [← List.reverse_reverse values, hv]
    simp [Scalar.values, reluBounds_eq]

/-- Function 3, the export `lipschitzRange`, called from any store with any four words, returns
without a trap the status and the words of the range and leaves the store unchanged. -/
theorem lipschitzRange_correct (env : HostEnv Unit) (store : Store Unit) (a b h m : UInt64) :
    Runs false env compiled.module 3 store [.i64 a, .i64 b, .i64 h, .i64 m].reverse
      (RangeOutcome store a b h m) :=
  (compiled.lipschitzRange.pure env store (a, b, h, m)).mono fun _ values ⟨hs, hv⟩ => by
    refine ⟨hs, (rangeResult a b h m).1, (rangeResult a b h m).2.1, (rangeResult a b h m).2.2, ?_,
      rangeResult_spec a b h m⟩
    rw [← List.reverse_reverse values, hv]
    simp [Scalar.values, lipschitzRange_eq]

/-- The lower line `x/2 + 1/4` and the upper line `x/2 + 1/2` on `[-1, 1]`: the lower line passes
at both ends and fails at 0, so the status is 2. -/
theorem relu_zero_example :
    reluBounds 4294901760 65536 32768 16384 32768 32768 = 2 ∧
      val 4294901760 = -1 ∧ val 65536 = 1 ∧ val 32768 = 1 / 2 ∧ val 16384 = 1 / 4 ∧
      val 32768 * val 4294901760 + val 16384 ≤ max 0 (val 4294901760) ∧
      val 32768 * val 65536 + val 16384 ≤ max 0 (val 65536) ∧
      ¬val 32768 * 0 + val 16384 ≤ max 0 0 := by
  have e1 : val 4294901760 = -1 := by norm_num [val, raw]
  have e2 : val 65536 = 1 := by norm_num [val, raw]
  have e3 : val 32768 = 1 / 2 := by norm_num [val, raw]
  have e4 : val 16384 = 1 / 4 := by norm_num [val, raw]
  refine ⟨by decide, e1, e2, e3, e4, ?_, ?_, ?_⟩ <;> simp only [e1, e2, e3, e4] <;> norm_num

/-- `lipschitzRange` on the raw words `A = B = 0` and `H = M = 1`: status 0 and the signed
numerators -1 and 1, the ends `∓2^-33`. -/
theorem range_unit_example :
    lipschitzRange 0 0 1 1 = (0, 18446744073709551615, 1) ∧
      (18446744073709551615 : UInt64).toInt64.toInt = -1 ∧ (1 : UInt64).toInt64.toInt = 1 ∧
      lowerEnd (val 0) (val 0) (val 1) (val 1) = -1 / 2 ^ 33 ∧
      upperEnd (val 0) (val 0) (val 1) (val 1) = 1 / 2 ^ 33 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;> norm_num [lowerEnd, upperEnd, val, raw]

#print axioms compiled.bytes
#print axioms compiled.validity
#print axioms interface
#print axioms reluBounds_correct
#print axioms lipschitzRange_correct
#print axioms relu_zero_example
#print axioms range_unit_example

end Examples.ExactBounds
