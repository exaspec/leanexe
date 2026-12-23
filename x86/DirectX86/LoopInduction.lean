module

public import DirectX86.LoopSource

/-! Total correctness for the loop, relative to an invariant and one
proof for the intervening body. The induction handles arbitrary iteration
counts and does not impose a common native time bound on the body. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

abbrev Invariant (α : Type) := Snapshot α → IntRegs → MachineView → Prop

variable {α : Type}

def Stable (X : Setting) (l : Layout) (I : Invariant α) : Prop :=
  ∀ {s r b v w}, I s r v → Keeps r b → Outside X l.sp l.n v w → I s b w

/-- Prove the body once, starting after the loop test. At the end of
the body the old index and bound still agree. The invariant anticipates
the pending increment. There is no control-flow or jump premise. -/
def Body (X : Setting) (l : Layout) (m : Wasm.Module) (env : Wasm.HostEnv α)
    (p : Wasm.Program) (I : Invariant α) (minFuel : Nat) : Prop :=
  ∀ fuel (s : Snapshot α) r v, minFuel ≤ fuel → Indexed s → s.ws 9 < s.ws 6 →
    I s r v → l.Here X 86 (tested s.ws) r v →
    Path X (fun c u => ∃ t : Snapshot α,
      Indexed t ∧ t.ws 9 = s.ws 9 ∧ t.ws 6 = s.ws 6 ∧ I t.inc c u ∧
      l.Here X 1190 t.ws c u ∧
      ∀ rest, Wasm.exec (fuel+1) m s.st s.frame (p ++ rest) env =
        Wasm.exec (fuel+1) m t.st t.frame rest env) r v

def Complete (X : Setting) (l : Layout) (m : Wasm.Module) (env : Wasm.HostEnv α)
    (p : Wasm.Program) (I : Invariant α) (minFuel : Nat) : Prop :=
  ∀ (s : Snapshot α) r v fuel, Indexed s → s.ws 9 ≤ s.ws 6 →
    minFuel + ((s.ws 6).toNat - (s.ws 9).toNat) ≤ fuel →
    I s r v → l.Here X 0 s.ws r v →
    Path X (fun b w => ∃ t : Snapshot α, Indexed t ∧ t.ws 6 = s.ws 6 ∧ t.ws 9 = s.ws 6 ∧
      I t b w ∧ l.Here X 1272 (tested t.ws) b w ∧
      Wasm.execOne (fuel+2) m s.st s.frame (stmt p) env = .Break 0 t.st t.frame) r v

theorem iterations {X : Setting} {l : Layout} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {p : Wasm.Program} {I : Invariant α} {minFuel : Nat}
    (h : Valid m l) (stable : Stable X l I) (body : Body X l m env p I minFuel) :
    Complete X l m env p I minFuel := by
  intro s r v fuel
  induction fuel using Nat.strongRecOn generalizing s r v with
  | ind fuel ih =>
    intro indexed bounded enough inv atTop
    refine (h.enter atTop).bind ?_
    rintro a u ⟨atA, regs, outside⟩
    have preserved := stable inv regs outside
    have first := indexed.head m env p fuel
    change (s.ws 9).toNat ≤ (s.ws 6).toNat at bounded
    by_cases lt : s.ws 9 < s.ws 6
    · rw [ite_eq_left lt] at atA first
      refine (body fuel s a u (by omega) indexed lt preserved atA).bind ?_
      rintro c z ⟨t, localT, index, width, next, atEnd, was⟩
      obtain ⟨f, tail⟩ := h.back t.ps t.ls t.ws localT.params localT.locals localT.index
      have done := tail.2.2.1 fuel t.st env
      have iterationDone : Wasm.exec (fuel+1) m s.st s.frame (iteration p) env =
          .Break 0 t.inc.st t.inc.frame :=
        first.trans ((was _).trans done)
      have again := restart (s := s) (t := t.inc) iterationDone
      refine Path.more (h.again tail.2.2.2 atEnd) ?_
      rintro d y ⟨jumped, keep, same⟩
      have old : (s.ws 9).toNat < (s.ws 6).toNat := lt
      have limit := (s.ws 6).toNat_lt
      have newIndex : (t.inc.ws 9).toNat = (s.ws 9).toNat + 1 := by
        change (t.ws 9 + 1).toNat = _
        rw [index, UInt64.toNat_add]
        change (_ + 1) % 2^64 = _
        omega
      have newWidth : t.inc.ws 6 = s.ws 6 := width
      have newBound : t.inc.ws 9 ≤ t.inc.ws 6 := by
        change (t.inc.ws 9).toNat ≤ (t.inc.ws 6).toNat
        rw [newIndex, newWidth]
        exact old
      cases fuel with
      | zero => omega
      | succ k =>
        refine (ih k (by omega) t.inc d y localT.inc newBound ?_
          (stable next keep same) jumped).bind ?_
        · rw [newWidth, newIndex]
          omega
        rintro b w ⟨out, ok, fixed, full, restored, atExit, equality⟩
        exact .done ⟨out, ok, fixed.trans newWidth, full.trans newWidth, restored, atExit,
          again.trans equality⟩
    · rw [ite_eq_right lt] at atA first
      have eq : s.ws 9 = s.ws 6 := UInt64.le_antisymm bounded (Nat.le_of_not_lt lt)
      exact .done ⟨s, indexed, rfl, eq, preserved, atA, leave first⟩

#print axioms iterations

end LeanExe.X86.Loop
