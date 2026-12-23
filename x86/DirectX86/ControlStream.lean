module

public import DirectX86.ControlSimulation

/-! Lift a checked entry to a stream of native calls. The environment
sets up each call and can observe the full ABI postcondition before
supplying the next row. Row-dependent loop counts need no common bound. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {Row : Type}

def totals (f : UInt64 → Row → UInt64) : UInt64 → List Row → List UInt64
  | _, [] => []
  | s, x :: xs => f s x :: totals f (f s x) xs

theorem totals_length (f : UInt64 → Row → UInt64) (s : UInt64) (xs : List Row) :
    (totals f s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [totals, ih]

theorem totals_prefix (f : UInt64 → Row → UInt64) (s : UInt64) (xs : List Row)
    (i : Nat) (lt : i < xs.length) :
    (totals f s xs)[i]? = some ((xs.take (i+1)).foldl f s) := by
  induction xs generalizing s i with
  | nil => simp at lt
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (f s x) j (Nat.lt_of_succ_lt_succ lt)

def RunsRows (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat)
    (fn : Function) (plan : Storage) (off : Nat)
    (argv : UInt64 → Row → Words) (steps : UInt64 → Row → Nat) :
    UInt64 → List Row → List UInt64 → Prop
  | _, [], ys => ys = []
  | _, _ :: _, [] => False
  | s, x :: xs, y :: ys =>
    let args := argv s x
    let stop := im.entries[m.imports.length+i+1]?.getD im.code.size
    let size := readWord im.code (off+34)
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
        {sp bp low p q balance : U64} {caller scratch : Words},
      MappedCall e (pos+off) (stop-off) size (size/8) X a v (base+off) count sp bp p q
        balance caller args scratch →
      plan.ready m im e pos i fn off (steps s x) X v base count sp bp low p q balance →
      base+stop ≤ low.toNat → low.toNat ≤ bp.toNat →
      (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
      Budget.restartSafe X.config → readWord im.code (off+1) ≤ balance.toNat →
      fn.numParams ≤ count → 0 < count →
      Path X (fun b w => Copy.Success X a v (caller 2).toBitVec p q balance low sp count
          args y b w ∧ RunsRows m im e pos i fn plan off argv steps y xs ys) a v

theorem Implements.streamAs {m : Module} {im : Native.Image} {e : Disk}
    {pos i off : Nat} {fn : Function} {plan : Storage} {abi : Convention}
    (h : Implements m im e pos i fn plan abi)
    (entry : im.entries[m.imports.length+i]? = some off)
    (argv : UInt64 → Row → Words) (steps : UInt64 → Row → Nat) (f : UInt64 → Row → UInt64)
    (source : ∀ s x, Invocation abi m (m.imports.length+i) fn (m.initialStore : Store Unit)
      {} (steps s x) (argv s x) (f s x))
    (s : UInt64) (xs : List Row) :
    RunsRows m im e pos i fn plan off argv steps s xs (totals f s xs) := by
  obtain ⟨start, here, _, execute⟩ := h
  have eq := Option.some.inj (here.symm.trans entry)
  subst start
  induction xs generalizing s with
  | nil => exact rfl
  | cons x xs ih =>
    rw [totals, RunsRows]
    intro X a v base count sp bp low p q balance caller scratch init space below depth
      apart policy paid room nonempty
    refine (execute (base := base) (args := argv s x) (source s x) init space
      below depth apart policy paid room nonempty).bind ?_
    exact fun _ _ post => .done ⟨post, ih (f s x)⟩

theorem Implements.stream {m : Module} {im : Native.Image} {e : Disk}
    {pos i off : Nat} {fn : Function} {plan : Storage}
    (h : Implements m im e pos i fn plan)
    (entry : im.entries[m.imports.length+i]? = some off)
    (argv : UInt64 → Row → Words) (steps : UInt64 → Row → Nat) (f : UInt64 → Row → UInt64)
    (source : ∀ s x, run (steps s x) m (m.imports.length+i) (m.initialStore : Store Unit)
      (arguments fn.numParams (argv s x)).reverse {} = .Success [.i64 (f s x)] m.initialStore)
    (s : UInt64) (xs : List Row) :
    RunsRows m im e pos i fn plan off argv steps s xs (totals f s xs) := by
  exact h.streamAs entry argv steps f source s xs

#print axioms Implements.streamAs
#print axioms Implements.stream
#print axioms totals_prefix

end LeanExe.X86.Link
