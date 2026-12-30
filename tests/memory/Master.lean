import Verified.Memory.Master
import Library.Random.Lcg.Master
import Library.Random.Xorshift.Master

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization

namespace MasterTests

def Computes {α : Type} [Scalar α] (m : Module) (ts : List (Array UInt64))
    (name : String) (cost : Nat) (f : α → UInt64) : Prop :=
  ∃ k, ({ name := name, funcIdx := k } : Wasm.Export) ∈ m.exports ∧
    ∀ (env : HostEnv Unit) (x : α),
      Runs false env m k m.initialStore (Scalar.values x).reverse fun s vs =>
        vs = [.i64 (f x)] ∧ ∃ h : Heap, Ready m ts h s ∧
          h.top.toNat ≤ (initialHeap ts).top.toNat + cost

theorem result {α : Type} [Scalar α] {m : Module} {ts : List (Array UInt64)}
    {name : String} {cost : Nat} {R : α → UInt64 → Prop}
    (hr : Ready m ts (initialHeap ts) m.initialStore)
    (cap : (initialHeap ts).Within (m.initialStore : Store Unit) m cost)
    (source : Master m ts name (fun _ => cost) (fun _ => True) R) :
    ∃ f : α → UInt64, (∀ x, R x (f x)) ∧ Computes m ts name cost f := by
  obtain ⟨k, exported, f, calls⟩ := source
  have run (env : HostEnv Unit) (x : α) :=
    calls env (initialHeap ts) m.initialStore (Scalar.values x) x
      hr rfl Separate.nil (fun _ _ => Apart.nil) trivial cap
  refine ⟨f, ?_, k, exported, ?_⟩
  · intro x
    obtain ⟨N, h⟩ := (run default x).terminatesWith
    obtain ⟨_, _, _, _, answer, _⟩ := h N le_rfl
    exact answer
  · intro env x
    apply (run env x).mono
    rintro s vs ⟨heap, _, owned, ready, bound, _⟩
    refine ⟨?_, heap, ready, bound⟩
    have values : vs.reverse = [.i64 (f x)] := owned
    simpa using congrArg List.reverse values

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
  obtain ⟨ready, room⟩ := file.initial hr cap
  obtain ⟨f, hf, ha⟩ := result ready (room.mono (Nat.zero_le _)) (file.equivalent.master first)
  obtain ⟨g, hg, hb⟩ := result ready room (file.equivalent.master second)
  have eq : g = f := funext fun x => unique x _ _ (hg x) (hf x)
  exact ⟨n, file.decoded, f, hf, ha, eq ▸ hb⟩

open Function

namespace Lcg
open Library.Random.Lcg

optimized_file out Library.Random.Lcg.compiled.module runtime "../../build/optimized/Oruntime/lcg.wasm"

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

optimized_file out Library.Random.Xorshift.compiled.module runtime "../../build/optimized/Oruntime/xorshift.wasm"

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

#print axioms Equivalent.initialStore
#print axioms Equivalent.ready
#print axioms Equivalent.master
#print axioms Artifact.initial
#print axioms Artifact.master
#print axioms result
#print axioms agree
#print axioms Lcg.same
#print axioms Xor.same

end MasterTests
