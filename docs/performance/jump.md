# Comparing two exports of the same file

The [linear congruential generator](../../Library/Random/Lcg/Program.lean) and [xorshift](../../Library/Random/Xorshift/Program.lean) each export two ways to compute the state after `n` steps.  `advance` runs the recurrence `n` times.  `jump` makes 64 passes, one per bit of `n`.  Each pass squares the current map and includes the current power in the result when the bit is set.  The linear congruential generator (LCG) represents the map by two coefficients.  Xorshift uses 64 columns of 64 bits each.

## Agreement and resource bounds

For each [runtime file](../../LeanExe/Optimization/README.md#runtime-profile), the proof establishes that both exports return the same word for every 64-bit seed and step count.  Each call starts in a fresh instance.  The [LCG specification](../../Library/Random/Lcg/Master.lean) uses iteration modulo 2⁶⁴.  The [xorshift specification](../../Library/Random/Xorshift/Master.lean) uses iteration on bit vectors.

The proof keeps the two heap bounds separate.  Both `advance` calls and the LCG `jump` leave the heap pointer at its initial value of 4,096.  The xorshift `jump` allows [36,920 bytes of growth](../../Library/Random/Xorshift/Verified.lean).  The kernel checks that the initial store has room in each file.

[`Runs false`](../../LeanExe/Pipeline/Aborts.lean) gives a fuel threshold for each call.  At or above both thresholds, the returned words agree.  A [Wasm rewrite](../../LeanExe/Optimization/README.md#proof-boundary-and-extension) must preserve the outcome at every fuel value, including exhaustion, and the effects on the store.  The caller selects the export.

## Checked example

After `make build` and `make file-opt-lcg file-opt-xorshift OPT=runtime`, both files are in `build/optimized/Oruntime/`.  With the example saved beside them as `Compare.lean`, `tests/axioms.sh build/optimized/Oruntime/Compare.lean` checks both proofs.

The lemma `result` takes the function from a [master theorem](masters.md), proves that it satisfies the relation on every input, and transfers its call to the decoded module.  The lemma `agree` uses uniqueness of the result to identify the functions from the two master theorems.  The arguments and result use Wasm's stack order.

```lean
import Verified.Memory.Optimized
import Library.Random.Lcg.Master
import Library.Random.Xorshift.Master

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization

namespace Compare

theorem initial {m n : Module} (eq : Equivalent m n) :
    (m.initialStore : Store Unit) = n.initialStore := by
  have h : n.funcs.length = m.funcs.length := by
    simpa only [List.length_map] using congrArg List.length eq.frames
  rw [← eq.metadata]
  unfold Wasm.Module.initialStore
  dsimp only
  rw [h]

def Computes {α : Type} [Scalar α] (m : Module) (ts : List (Array UInt64))
    (name : String) (cost : Nat) (f : α → UInt64) : Prop :=
  ∃ k, ({ name := name, funcIdx := k } : Wasm.Export) ∈ m.exports ∧
    ∀ (env : HostEnv Unit) (x : α),
      Runs false env m k m.initialStore (Scalar.values x).reverse fun s vs =>
        vs = [.i64 (f x)] ∧ ∃ h : Heap, Ready m ts h s ∧
          h.top.toNat ≤ (initialHeap ts).top.toNat + cost

theorem result {α : Type} [Scalar α] {m n : Module} {ts : List (Array UInt64)}
    {name : String} {cost : Nat} {R : α → UInt64 → Prop}
    (eq : Equivalent m n) (hr : Ready m ts (initialHeap ts) m.initialStore)
    (cap : (initialHeap ts).Within (m.initialStore : Store Unit) m cost)
    (source : Master m ts name (fun _ => cost) (fun _ => True) R) :
    ∃ f : α → UInt64, (∀ x, R x (f x)) ∧ Computes n ts name cost f := by
  obtain ⟨k, exported, f, calls⟩ := source
  have run (env : HostEnv Unit) (x : α) :=
    eq.transfer (calls env (initialHeap ts) m.initialStore (Scalar.values x) x
      hr rfl Separate.nil (fun _ _ => Apart.nil) trivial cap)
  refine ⟨f, ?_, k, ?_, ?_⟩
  · intro x
    obtain ⟨N, h⟩ := (run default x).terminatesWith
    obtain ⟨_, _, _, _, answer, _⟩ := h N le_rfl
    exact answer
  · rw [← eq.metadata] at exported
    exact exported
  · intro env x
    rw [← initial eq]
    apply (run env x).mono
    rintro s vs ⟨heap, _, owned, ready, bound, _⟩
    refine ⟨?_, heap, ?_, bound⟩
    · have values : vs.reverse = [.i64 (f x)] := owned
      simpa using congrArg List.reverse values
    · rw [← eq.metadata] at ready
      exact ready

def Agree {α : Type} [Scalar α] (bytes : ByteArray) (ts : List (Array UInt64))
    (a b : String) (cost : Nat) (R : α → UInt64 → Prop) : Prop :=
  ∃ m, Wasm.Encoding.decode bytes = .ok m ∧
    ∃ f : α → UInt64, (∀ x, R x (f x)) ∧
      Computes m ts a 0 f ∧ Computes m ts b cost f

theorem agree {α : Type} [Scalar α] {m n : Module} {bytes : ByteArray} {fmt : OutputFormat}
    {ts : List (Array UInt64)} {a b : String} {cost : Nat} {R : α → UInt64 → Prop}
    (file : Artifact m n bytes fmt) (hr : Ready m ts (initialHeap ts) m.initialStore)
    (cap : (initialHeap ts).Within (m.initialStore : Store Unit) m cost)
    (first : Master m ts a (fun _ => 0) (fun _ => True) R)
    (second : Master m ts b (fun _ => cost) (fun _ => True) R)
    (unique : ∀ x y z, R x y → R x z → y = z) :
    Agree bytes ts a b cost R := by
  obtain ⟨f, hf, ha⟩ := result file.equivalent hr (cap.mono (Nat.zero_le _)) first
  obtain ⟨g, hg, hb⟩ := result file.equivalent hr cap second
  have eq : g = f := funext fun x => unique x _ _ (hg x) (hf x)
  exact ⟨n, file.decoded, f, hf, ha, eq ▸ hb⟩

open Function

namespace Lcg
open Library.Random.Lcg

optimized_file out Library.Random.Lcg.compiled.module runtime "lcg.wasm"

theorem same : Agree out.bytes compiled.tables "advance" "jump" 0
    (fun (x : UInt64 × UInt64) y => y.toNat =
      (fun s => (6364136223846793005 * s + 1442695040888963407) % 2 ^ 64)^[x.1.toNat]
        x.2.toNat) := by
  apply agree out.file (Ready.initial rfl compiled.initial) (by decide +kernel)
  · rw [← show compiled.advance.bound = fun _ => 0 from
      funext fun x => compiled.advance.bound_eq x.1 x.2]
    exact advance_master
  · rw [← show compiled.jump.bound = fun _ => 0 from
      funext fun x => compiled.jump.bound_eq x.1 x.2]
    exact jump_master
  · exact fun _ _ _ a b => UInt64.toNat_inj.mp (a.trans b.symm)

end Lcg

namespace Xor
open Library.Random.Xorshift

optimized_file out Library.Random.Xorshift.compiled.module runtime "xorshift.wasm"

theorem same : Agree out.bytes compiled.tables "advance" "jump" 36920
    (fun (x : UInt64 × UInt64) y => y.toBitVec = xor64^[x.1.toNat] x.2.toBitVec) := by
  apply agree out.file (Ready.initial rfl compiled.initial) (by decide +kernel)
  · rw [← show compiled.advance.bound = fun _ => 0 from
      funext fun x => compiled.advance.bound_eq x.1 x.2]
    exact advance_master
  · rw [← show compiled.jump.bound = fun _ => 36920 from funext jump_bound]
    exact jump_master
  · exact fun _ _ _ a b => UInt64.toBitVec_inj.mp (a.trans b.symm)

end Xor

#print axioms initial
#print axioms result
#print axioms agree
#print axioms Lcg.same
#print axioms Xor.same

end Compare
```
