module

public import DirectX86.CountedCertificate

/-! Compose a compiler equation and a simulation together. Each assertion
relates source and machine states at one boundary. The compiler threads
the exact builder through the same split of the Wasm input. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native
open LeanExe.X86.Loop LeanExe.X86.Dispatch

abbrev Relation (α : Type) :=
  Wasm.Store α → Wasm.Locals → IntRegs → MachineView → Prop

structure Context (α : Type) where
  m : Wasm.Module
  f : Frame
  depth : Nat
  labels : List Target
  stack : Stack
  env : Wasm.HostEnv α
  fuel : Nat
  X : Setting

variable {α : Type}

def Context.emit (c : Context α) (p : Wasm.Program) (b : Builder) :=
  (sequence c.m c.f (c.depth+1) c.labels c.stack p).run b

def Simulates (c : Context α) (p : Wasm.Program) (P Q : Relation α) : Prop :=
  ∀ st ls r v, P st ls r v →
    Path c.X (fun b w => ∃ t us, Q t us b w ∧
      ∀ rest, Wasm.exec c.fuel c.m st ls (p ++ rest) c.env =
        Wasm.exec c.fuel c.m t us rest c.env) r v

structure Stage (c : Context α) (p : Wasm.Program) (b d : Builder) (P Q : Relation α) : Prop where
  compiled : c.emit p b = .ok (some c.stack, d)
  run : Simulates c p P Q

variable {c : Context α} {p q : Wasm.Program} {b d e : Builder} {P Q R : Relation α}

theorem Stage.resume (h : Stage c p b d P Q) (rest : Wasm.Program) :
    c.emit (p ++ rest) b = c.emit rest d :=
  sequence_balance rest h.compiled

theorem Stage.append (h : Stage c p b d P Q) (g : Stage c q d e Q R) :
    Stage c (p ++ q) b e P R := by
  refine ⟨(h.resume q).trans g.compiled, ?_⟩
  intro st ls r v start
  refine (h.run st ls r v start).bind ?_
  rintro a u ⟨t, us, mid, first⟩
  refine (g.run t us a u mid).bind ?_
  rintro z w ⟨y, ys, fin, last⟩
  refine .done ⟨y, ys, fin, ?_⟩
  intro rest
  rw [List.append_assoc, first, last]

theorem Stage.consequence {P' Q' : Relation α} (h : Stage c p b d P Q)
    (pre : ∀ st ls r v, P' st ls r v → P st ls r v)
    (post : ∀ st ls r v, Q st ls r v → Q' st ls r v) : Stage c p b d P' Q' := by
  refine ⟨h.compiled, ?_⟩
  intro st ls r v start
  refine (h.run st ls r v (pre _ _ _ _ start)).bind ?_
  rintro a u ⟨t, us, mid, source⟩
  exact .done ⟨t, us, post _ _ _ _ mid, source⟩

theorem Stage.finish (h : Stage c p b d P Q) {st ls r v} (start : P st ls r v) :
    Path c.X (fun a u => ∃ t us, Q t us a u ∧
      Wasm.exec c.fuel c.m st ls p c.env = .Fallthrough t us) r v := by
  refine (h.run st ls r v start).bind ?_
  rintro a u ⟨t, us, mid, source⟩
  have done := source []
  simp only [List.append_nil, Wasm.exec] at done
  exact .done ⟨t, us, mid, done⟩

#print axioms Stage.resume
#print axioms Stage.append
#print axioms Stage.consequence
#print axioms Stage.finish

end LeanExe.X86.Native
