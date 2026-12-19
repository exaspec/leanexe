module

public import DirectX86.PlainList

/-! Composition for the production compiler's iterative pass. A prefix
can fail, close the current path, or hand a builder to the suffix. -/

@[expose] public section

namespace LeanExe.X86.Native
open LeanExe.X86.Slot

def ProperStep (p : Build (ForInStep State)) : Prop :=
  ∀ b step c, p.run b = .ok (step, c) →
    match step with
    | .done s => s.1 = some none
    | .yield s => s.1 = none

theorem ProperStep.bind {α : Type} (p : Build α) (f : α → Build (ForInStep State))
    (h : ∀ a, ProperStep (f a)) : ProperStep (p >>= f) := by
  intro b step c eq
  rw [StateT.run_bind] at eq
  cases run : p.run b with
  | error msg => rw [run] at eq; contradiction
  | ok z =>
    rw [run] at eq
    exact h z.1 z.2 step c eq

theorem ProperStep.stop (s : Stack) : ProperStep (pure (.done (some none, s))) := by
  rintro b step c eq
  change Except.ok _ = _ at eq
  cases eq
  rfl

theorem ProperStep.more (s : Stack) : ProperStep (pure (.yield (none, s))) := by
  rintro b step c eq
  change Except.ok _ = _ at eq
  cases eq
  rfl

def continueWith (rest : Stack → Build (Option Stack)) :
    Except String (Option Stack × Builder) → Except String (Option Stack × Builder)
  | .ok (some s, b) => (rest s).run b
  | other => other

theorem pass_append (p q : Wasm.Program) (s : Stack) (b : Builder)
    (step : Wasm.Instruction → State → Build (ForInStep State))
    (finish : State → Build (Option Stack))
    (ok : ∀ i t, ProperStep (step i (none, t)))
    (done : ∀ t, finish (some none, t) = pure none)
    (next : ∀ t, finish (none, t) = pure (some t)) :
    (forIn (p ++ q) (none, s) step >>= finish).run b =
      continueWith (fun t => forIn q (none, t) step >>= finish)
        ((forIn p (none, s) step >>= finish).run b) := by
  induction p generalizing s b with
  | nil =>
    simp only [List.nil_append, List.forIn_nil, pure_bind, next]
    rfl
  | cons i p ih =>
    simp only [List.cons_append, List.forIn_cons, bind_assoc, StateT.run_bind]
    cases run : (step i (none, s)).run b with
    | error msg => rfl
    | ok z =>
      obtain ⟨o, c⟩ := z
      have good := ok i s b o c run
      cases o with
      | done x =>
        obtain ⟨ret, t⟩ := x
        change ret = some none at good
        subst ret
        change (finish (some none, t)).run c = continueWith _ ((finish (some none, t)).run c)
        rw [done]
        rfl
      | yield x =>
        obtain ⟨ret, t⟩ := x
        change ret = none at good
        subst ret
        exact ih t c

#print axioms pass_append

theorem pass_split (p q : Wasm.Program) (s : Stack)
    (step : Wasm.Instruction → State → Build (ForInStep State))
    (finish : State → Build (Option Stack))
    (ok : ∀ i t, ProperStep (step i (none, t)))
    (done : ∀ t, finish (some none, t) = pure none)
    (next : ∀ t, finish (none, t) = pure (some t)) :
    ∃ rest : Stack → Build (Option Stack), rest s = (forIn q (none, s) step >>= finish) ∧
    ∀ b, (forIn (p ++ q) (none, s) step >>= finish).run b =
      continueWith rest ((forIn p (none, s) step >>= finish).run b) :=
  ⟨fun t => forIn q (none, t) step >>= finish, rfl,
    fun b => pass_append p q s b step finish ok done next⟩

/-- The suffix keeps the original block base even if the prefix leaves
additional operands. At the original stack the suffix is precisely a
fresh invocation of sequence. -/
theorem sequence_split (m : Wasm.Module) (f : Frame) (depth : Nat) (targets : List Target)
    (s : Stack) (p q : Wasm.Program) :
    ∃ rest : Stack → Build (Option Stack), rest s = sequence m f (depth+1) targets s q ∧
    ∀ b, (sequence m f (depth+1) targets s (p ++ q)).run b =
      continueWith rest ((sequence m f (depth+1) targets s p).run b) := by
  simp only [sequence.eq_2]
  refine pass_split p q s _ _ ?_ (fun _ => rfl) (fun _ => rfl)
  intro i t
  cases i <;> first
    | exact ProperStep.bind _ _ (fun _ => ProperStep.more _)
    | exact ProperStep.bind _ _ (fun _ => ProperStep.stop _)
    | skip
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    repeat' first
      | apply ProperStep.more
      | apply ProperStep.stop
      | refine ProperStep.bind _ _ ?_; intro z
      | split

variable {m : Wasm.Module} {f : Frame} {depth : Nat} {targets : List Target}
  {s : Stack} {p : Wasm.Program} {b c : Builder}

theorem sequence_balance (q : Wasm.Program)
    (h : (sequence m f (depth+1) targets s p).run b = .ok (some s, c)) :
    (sequence m f (depth+1) targets s (p ++ q)).run b =
      (sequence m f (depth+1) targets s q).run c := by
  obtain ⟨rest, same, eq⟩ := sequence_split m f depth targets s p q
  rw [eq, h, continueWith, same]

theorem sequence_closed (q : Wasm.Program)
    (h : (sequence m f (depth+1) targets s p).run b = .ok (none, c)) :
    (sequence m f (depth+1) targets s (p ++ q)).run b = .ok (none, c) := by
  obtain ⟨_, _, eq⟩ := sequence_split m f depth targets s p q
  rw [eq, h]
  rfl

theorem sequence_failure (q : Wasm.Program) {msg : String}
    (h : (sequence m f (depth+1) targets s p).run b = .error msg) :
    (sequence m f (depth+1) targets s (p ++ q)).run b = .error msg := by
  obtain ⟨_, _, eq⟩ := sequence_split m f depth targets s p q
  rw [eq, h]
  rfl

#print axioms sequence_split
#print axioms sequence_balance
#print axioms sequence_closed
#print axioms sequence_failure

end LeanExe.X86.Native
