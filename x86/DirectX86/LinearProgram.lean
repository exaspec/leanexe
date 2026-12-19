module

public import DirectX86.LinearCheck

/-! A single validation of a straight-line body yields a proof for all
argument words, all ambient scratch contents and all suffix programs. -/

@[expose] public section

namespace LeanExe.X86.Slot.Linear

def Effect.thenDo (a b : Effect) : Effect :=
  ⟨b.height, a.code ++ b.code, max a.peak b.peak, a.steps + b.steps⟩

def analyze (k n : Nat) : Nat → Wasm.Program → Option Effect
  | h, [] => some ⟨h, [], 0, 0⟩
  | h, i :: p => do
    let op ← parse i
    let a ← check k n op h
    let b ← analyze k n a.height p
    return a.thenDo b

variable {k n h : Nat} {p : Wasm.Program} {a : Effect}

theorem analyze_ok (m : Wasm.Module) (ok : analyze k n h p = some a) :
    Advances m k n h a.height p a.code a.peak a.steps := by
  induction p generalizing h a with
  | nil =>
    rw [analyze] at ok
    cases ok
    exact idle m k n h
  | cons i p ih =>
    rw [analyze] at ok
    obtain ⟨op, found, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨first, checked, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest, recursed, eq⟩ := Option.bind_eq_some_iff.mp ok
    change some (first.thenDo rest) = some a at eq
    cases eq
    rw [← parsed found]
    intro ws
    obtain ⟨mid, one⟩ := check_ok m checked ws
    obtain ⟨us, two⟩ := ih recursed mid
    exact ⟨us, one.append two⟩

def validate (fn : Wasm.Function) (n : Nat) : Option Effect := do
  let k := fn.params.length
  guard (decide (fn.params = List.replicate k .i64) && fn.locals.isEmpty &&
    decide (fn.results = [.i64]))
  let a ← analyze k n 0 fn.body
  guard (a.height == 1)
  return a

theorem validate_ok (m : Wasm.Module) {fn : Wasm.Function} (ok : validate fn n = some a) :
    WordFlow m fn n fn.params.length a.peak a.steps a.code := by
  unfold validate at ok
  obtain ⟨_, sig, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, run, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, height, eq⟩ := Option.bind_eq_some_iff.mp ok
  simp only [Bool.and_eq_true, decide_eq_true_eq,
    List.isEmpty_iff, beq_iff_eq] at sig height
  unfold guard at sig height
  split at sig <;> try contradiction
  rename_i shape
  split at height <;> try contradiction
  rename_i one
  change some b = some a at eq
  cases eq
  refine ⟨shape.1.1, shape.1.2, shape.2, ?_⟩
  intro ws
  obtain ⟨us, flow⟩ := analyze_ok m run ws
  rw [one] at flow
  exact ⟨us, _, flow⟩

#print axioms analyze_ok
#print axioms validate_ok

end LeanExe.X86.Slot.Linear
