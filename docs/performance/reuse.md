# Reusing a word array across Wasm calls

The [word reductions](../../Library/Numerics/Reductions/Word/Master.lean) compute sum and product modulo 2⁶⁴ and bitwise exclusive or.  In the [runtime file](../../LeanExe/Optimization/README.md#runtime-profile), the caller can allocate an input once and pass the same pointer to all three exports, in that order, any number of times.  Lean proves the results, continued ownership of the array, and the exact heap pointer after each cycle.

## Calls from Wasmtime

In a [Wasmtime session](../../hosts/wasmtime-host.c), `file-u64 0` reads a file of words, allocates an array in the module, and saves its pointer in slot 0.  Each `arg-ptr 0` passes that pointer to the next export.  Further cycles need only the six `arg-ptr` and `call` commands.

After `make build`, these commands run one cycle on the [131,072-word input](../../tests/native/bench_inputs.py).

```sh
make opt-check-libwordreductions OPT=runtime perf-cases build/performance/process
build/performance/process build/tools/leanexe-wasmtime-host session build/optimized/Oruntime/libwordreductions.wasm <<'EOF'
file-u64 0 build/performance/inputs/words-1m.bin
arg-ptr 0
call sumArray 1
arg-ptr 0
call productArray 1
arg-ptr 0
call xorArray 1
stats
memory-size
done
EOF
```

The sum, product, and exclusive or are 17,488,189,038,905,589,760, zero, and 7,141,459,535,563,194,368.  The final counters show one allocation and zero frees.  Linear memory occupies 17 pages, or 1,114,112 bytes.

## Proof of reuse

The [host model](../../Verified/Examples/HostArrays.lean) places the first array at address 4,144.  Allocation takes 48 bytes for the header, eight for the length, and eight per element.  For `n` words, the heap pointer after placement is `4,096 + 56 + 8n`.  With the [initial memory allowance](masters.md#initial-memory) of this file, the array can contain up to 536,862,201 words.

`Input` states that the heap owns the array and its last byte lies just below the heap pointer.  Each transferred `trapFree` proof bounds growth by zero.  The [region proof](../../LeanExe/Pipeline/Allocation.lean) preserves the header and contents.  The block therefore gives a lower bound on the final heap pointer equal to the upper bound.  The heap pointer has the same value before and after each call.

`file` checks the decoding equation and all four export indices.  In `session`, induction on the number of cycles applies each call theorem to the preceding call's final store.  [`Runs false`](../../LeanExe/Pipeline/Aborts.lean) gives each call a fuel threshold at or above which it returns the specified result without a trap.  The proof covers the Wasm file and the modeled host writes.  The host's file reader, Wasmtime, and the timer remain outside the proof.

After the commands above, `tests/axioms.sh tmp/perf/Session.lean` checks the proof saved at that path.  For the [grouped encoding](grouped.md), `make opt-check-libwordreductions OPT=runtime GROUP_LOCALS=1` prepares the file.  The example then uses `grouped_file` in place of `optimized_file` and `build/grouped` in place of `build/optimized`.

```lean
import Verified.Memory.Master
import Verified.Examples.HostArrays
import Library.Numerics.Reductions.Word.Master

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace Reuse

def Input (m : Module) (p : UInt64) (xs : Array UInt64) (s : Store Unit) : Prop :=
  ∃ h : Heap, h.At s ∧ h.Owned s p xs ∧ s.memoryCap m 0 ≤ 65535 ∧
    h.top.toNat = p.toNat + 8 * (xs.size + 1)

def Reads (m : Module) (name : String) (k : Nat) (g : Array UInt64 → UInt64) : Prop :=
  m.exports.find? (·.name == name) = some { name, funcIdx := k } ∧
  ∀ (env : HostEnv Unit) (s : Store Unit) (p : UInt64) (xs : Array UInt64), Input m p xs s →
    Runs false env m k s [.i64 p] fun final out => out = [.i64 (g xs)] ∧ Input m p xs final

theorem reads {m : Module} {name : String} {k : Nat} {f g : Array UInt64 → UInt64}
    {B : Array UInt64 → Nat}
    (entry : m.exports.find? (·.name == name) = some { name, funcIdx := k })
    (call : ImplementsA false m k f (fun _ _ _ => True)
      (fun x h _ h' _ => h'.top.toNat ≤ h.top.toNat + B x))
    (bound : ∀ x, B x = 0) (result : ∀ x, f x = g x) :
    Reads m name k g := by
  refine ⟨entry, ?_⟩
  rintro env s p xs ⟨h, ready, owned, cap, top⟩
  have arg : Represent.borrowed h s [.i64 p] xs := ⟨p, rfl, owned.borrowed⟩
  apply (call env s h [.i64 p] xs ready trivial arg Separate.nil cap).mono
  rintro final out ⟨h', ready', value, caps, frame, growth⟩
  have answer : out.reverse = [.i64 (f xs)] := value
  obtain ⟨bytes, region, _⟩ := frame _ owned.region (by simp [block]) Apart.nil
  have kept := (owned.keepIn ready' bytes region).1
  refine ⟨?_, h', ready', kept, memoryCap_le_of_caps caps cap, ?_⟩
  · simpa [result xs] using congrArg List.reverse answer
  · rw [bound] at growth
    have := kept.borrowed.below
    omega

def Start (m : Module) (ts : List (Array UInt64)) (limit : Nat) : Prop :=
  m.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
  ∀ (env : HostEnv Unit) (xs : Array UInt64), xs.size ≤ limit →
    let h := initialHeap ts
    let s : Store Unit := m.initialStore
    let a := place h s xs
    Runs false env m 0 s [.i64 (arrayBytes xs.size)] (fun final out =>
      out = [.i64 a.ptr] ∧ writeArray final a.ptr xs = a.store) ∧
    a.ptr.toNat = h.top.toNat + 48 ∧ Input m a.ptr xs a.store

theorem start {m n : Module} (eq : Equivalent m n) (rt : Verified.Runtime m)
    {ts : List (Array UInt64)} {limit : Nat}
    (entry : m.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0})
    (hr : Ready m ts (initialHeap ts) m.initialStore)
    (room : (initialHeap ts).Within (m.initialStore : Store Unit) m (8 * limit + 56)) :
    Start n ts limit := by
  unfold Start
  rw [← eq.metadata] at entry
  refine ⟨entry, ?_⟩
  intro env xs size
  rw [← eq.initialStore]
  intro h s a
  have ready : Ready m ts h s := hr
  have cap := ready.2.1
  have space : h.top.toNat + (8 * limit + 56) ≤ 65536 * s.memoryCap m 0 := room
  have hs : xs.size < 536870912 := by omega
  have need : (allocSize (arrayBytes xs.size)).toNat = 8 * (xs.size + 1) := by
    rw [allocSize_arrayBytes hs, arrayBytes_toNat hs]
  have fits : h.Fits (allocSize (arrayBytes xs.size)) := fits_of_room (by rw [need]; omega)
  have new := place_newArray (ws := xs) ready.1 fits hs
  have layout := place_bump (heap := h) (store := s) (ws := xs) rfl (by omega)
  refine ⟨?_, layout.1, a.heap, new.at_, new.owned, ?_, ?_⟩
  · apply eq.transfer
    refine (alloc_spec_runs false rt.memory32 rt.imports rt.alloc env h s
      (arrayBytes xs.size) ready.1 (by rw [arrayBytes_toNat hs]; omega) cap
      fun _ => Heap.Within.room (by unfold Heap.Within; rw [need]; omega) cap).mono ?_
    rintro final out ⟨-, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rw [← eq.metadata] at cap
    exact memoryCap_le_of_caps new.caps cap
  · have addr : a.ptr.toNat = h.top.toNat + 48 := layout.1
    have endp : a.heap.top.toNat = h.top.toNat + 8 * xs.size + 56 := layout.2.1
    omega

#print axioms reads
#print axioms start

open Library.Numerics.Reductions.Word

optimized_file opt Library.Numerics.Reductions.Word.compiled.module runtime "../../build/optimized/Oruntime/libwordreductions.wasm"

theorem file : ∃ m, Wasm.Encoding.decode opt.bytes = .ok m ∧
    Start m compiled.tables 536862201 ∧
    Reads m "sumArray" 2 (fun xs => xs.toList.sum) ∧
    Reads m "productArray" 3 (fun xs => xs.toList.prod) ∧
    Reads m "xorArray" 4 (fun xs => xs.toList.foldl (· ^^^ ·) 0) := by
  have exports : opt.module.exports = compiled.module.exports := by
    rw [← opt.equivalent.metadata]
  exact ⟨opt.module, opt.file.decoded,
    start opt.equivalent ⟨rfl, rfl, rfl, rfl⟩ rfl
      (Ready.initial rfl compiled.initial) (by decide +kernel),
    reads (by rw [exports]; rfl) opt.sumArray.trapFree compiled.sumArray.bound_eq sumArray_eq,
    reads (by rw [exports]; rfl) opt.productArray.trapFree compiled.productArray.bound_eq productArray_eq,
    reads (by rw [exports]; rfl) opt.xorArray.trapFree compiled.xorArray.bound_eq xorArray_eq⟩

#print axioms file

def Cycles (m : Module) (env : HostEnv Unit) (p : UInt64) (xs : Array UInt64) :
    Nat → Store Unit → Prop
  | 0, s => Input m p xs s
  | n + 1, s =>
    Runs false env m 2 s [.i64 p] fun s₁ a => a = [.i64 xs.toList.sum] ∧
    Runs false env m 3 s₁ [.i64 p] fun s₂ b => b = [.i64 xs.toList.prod] ∧
    Runs false env m 4 s₂ [.i64 p] fun s₃ c => c = [.i64 (xs.toList.foldl (· ^^^ ·) 0)] ∧
      Cycles m env p xs n s₃

theorem session : ∃ m, Wasm.Encoding.decode opt.bytes = .ok m ∧
    ∀ (env : HostEnv Unit) (xs : Array UInt64), xs.size ≤ 536862201 →
      Runs false env m 0 m.initialStore [.i64 (arrayBytes xs.size)] fun final out =>
        ∃ p : UInt64, out = [.i64 p] ∧ p.toNat = 4144 ∧
          ∀ n, Cycles m env p xs n (writeArray final p xs) := by
  obtain ⟨m, decoded, init, sum, prod, xor⟩ := file
  refine ⟨m, decoded, ?_⟩
  intro env xs size
  obtain ⟨alloc, addr, input⟩ := init.2 env xs size
  apply alloc.mono
  rintro final out ⟨hout, write⟩
  refine ⟨_, hout, addr, ?_⟩
  rw [write]
  suffices ∀ n s p, Input m p xs s → Cycles m env p xs n s from fun n => this n _ _ input
  intro n
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro s p h
    rw [Cycles]
    apply (sum.2 env s _ xs h).mono
    rintro s₁ a ⟨ha, h₁⟩
    refine ⟨ha, (prod.2 env s₁ _ xs h₁).mono ?_⟩
    rintro s₂ b ⟨hb, h₂⟩
    refine ⟨hb, (xor.2 env s₂ _ xs h₂).mono ?_⟩
    rintro s₃ c ⟨hc, h₃⟩
    exact ⟨hc, ih s₃ p h₃⟩

#print axioms session

end Reuse
```
