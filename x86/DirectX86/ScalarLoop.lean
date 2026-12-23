module

public import DirectX86.MaskSource

/-! A closed body proof for scalar fields. Only the mask positions
actually examined by the loop must be clear. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

variable {α : Type} {X : Setting} {l : Layout} {m : Wasm.Module}

def Snapshot.skip (s : Snapshot α) : Snapshot α :=
  {s with ws := masked (tested s.ws)}

theorem Indexed.skip {s : Snapshot α} (idx : Indexed s) : Indexed s.skip :=
  ⟨idx.params, idx.locals, idx.index, idx.width⟩

theorem Clear.advance {s : Snapshot α} (clear : Clear s) (lt : s.ws 9 < s.ws 6) :
    Clear s.skip.inc := by
  refine ⟨?_, ?_⟩
  · change (s.ls.set 8 _)[6]? = some (.i64 (s.ws 7))
    simpa [List.getElem?_set] using clear.1
  intro k fromIdx below
  refine clear.2 k ?_ below
  change (s.ws 9 + 1).toNat ≤ k.toNat at fromIdx
  rw [UInt64.toNat_add] at fromIdx
  change ((s.ws 9).toNat + 1) % 2^64 ≤ _ at fromIdx
  change (s.ws 9).toNat ≤ k.toNat
  change (s.ws 9).toNat < (s.ws 6).toNat at lt
  have bound := (s.ws 6).toNat_lt
  omega

def Preserved (X : Setting) (l : Layout) (a : Snapshot α) (r : IntRegs) (v : MachineView) :
    Invariant α := fun s b w =>
  Clear s ∧ s.st = a.st ∧ s.ps = a.ps ∧ s.ls = a.ls.set 8 (.i64 (s.ws 9)) ∧
  (∀ i, i ≠ 9 → i ≠ 13 → i ≠ 14 → s.ws i = a.ws i) ∧
  Keeps r b ∧ Outside X l.sp l.n v w

theorem preserved_stable (a : Snapshot α) (r : IntRegs) (v : MachineView) :
    Stable X l (Preserved X l a r v) := by
  rintro s b c w u ⟨clear, st, ps, ls, words, regs, out⟩ keep same
  exact ⟨clear, st, ps, ls, words, regs.trans keep, out.trans same⟩

theorem preserved_next {a s : Snapshot α} {r b c : IntRegs} {v w u : MachineView}
    (inv : Preserved X l a r v s b w) (lt : s.ws 9 < s.ws 6)
    (keep : Keeps b c) (same : Outside X l.sp l.n w u) :
    Preserved X l a r v s.skip.inc c u := by
  obtain ⟨clear, st, ps, ls, words, regs, out⟩ := inv
  refine ⟨clear.advance lt, st, ps, ?_, ?_, regs.trans keep, out.trans same⟩
  · change s.ls.set 8 (.i64 (s.ws 9 + 1)) = a.ls.set 8 (.i64 (s.ws 9 + 1))
    rw [ls, List.set_set]
  · intro i ix t u
    simp only [Snapshot.inc, Snapshot.skip, advanced, masked, tested, compared, args,
      shiftedWords, unequal, put, ix, t, u, ↓reduceIte]
    exact words i ix t u

def ScalarCode (l : Layout) : Prop :=
  ∃ arm, arm.length = 933 ∧ l.middle = maskBytes ++ (ifBytes ++ arm)

theorem body_scalar (h : Valid m l) (shape : ScalarCode l)
    (env : Wasm.HostEnv α) (child : Wasm.Program) (a : Snapshot α) r v :
    Body X l m env (maskProgram child) (Preserved X l a r v) 0 := by
  intro fuel s b w _ idx lt inv init
  obtain ⟨arm, size, middle⟩ := shape
  have clear := inv.1.2 _ (UInt64.le_refl _) lt
  have run : Interval l.n (tested s.ws) s.skip.ws l.middle 25 := by
    rw [middle]
    exact unmarked _ h.room arm size clear
  have steps := run X l.start l.sp b w (l.pre ++ l.first.map UInt8.toBitVec)
    (l.last.map UInt8.toBitVec ++ l.post)
  simp only [Layout.Here, Layout.text, List.map_append, List.append_assoc, List.length_append,
    List.length_map, h.first, h.body, Nat.add_assoc] at init steps
  refine .more (steps init) ?_
  rintro c u ⟨fin, regs, same⟩
  refine .done ⟨s.skip, idx.skip, rfl, rfl, preserved_next inv lt regs same, ?_, ?_⟩
  · simp only [Layout.Here, Layout.text, List.map_append, List.append_assoc]
    exact fin
  · intro rest
    exact idx.unmarked m env child rest fuel inv.1.1 clear

#print axioms Clear.advance
#print axioms preserved_next
#print axioms body_scalar

end LeanExe.X86.Loop
