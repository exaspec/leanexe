module

public import DirectX86.DepthCode

@[expose] public section

namespace LeanExe.X86.Execution.Depth
open Wasm Wasm.SmallStep

set_option maxRecDepth 12000

structure Bound (m : Wasm.Module) (im : Native.Image) (peak : Nat → Nat) : Prop where
  body : ∀ i f, m.imports.length ≤ i → m.funcs[i-m.imports.length]? = some f →
    charge m im i ≤ peak i ∧ Code peak (peak i - charge m im i) f.body

def Room (peak : Nat → Nat) (k : Nat) (s : List Activation) (p : Program) (cs : List ControlFrame) :=
  ∃ n, n + (s.map Activation.bytes).sum ≤ k ∧ Code peak n p ∧ Labels peak n cs

def Saved (peak : Nat → Nat) (k : Nat) (id : ModuleInstanceId) :
    List Activation → List CallFrame → Prop
  | _, [] => True
  | s, f :: fs => f.returningInstance = id ∧ Room peak k s.tail f.continuation f.control ∧
    Saved peak k id s.tail fs

structure Active {α : Type} (m : Wasm.Module) (peak : Nat → Nat) (k : Nat)
    (r : RuntimeEnv α) (s : List Activation) (p : Program) (cs : List ControlFrame)
    (fs : List CallFrame) : Prop where
  same : r.currentModule = m
  resolved : m.imports.length ≤ r.currentHost.funcs.length
  room : Room peak k s p cs
  saved : Saved peak k r.entry s fs

def Normal {α : Type} (m : Wasm.Module) (peak : Nat → Nat) (k : Nat)
    (s : List Activation) (x : Config α) :=
  match x.expr with
  | .running t => Active m peak k x.store.runtime s t.code t.control t.calls
  | _ => (s.map Activation.bytes).sum ≤ k

def Unwinding {α : Type} (m : Wasm.Module) (peak : Nat → Nat) (k : Nat) (x : Config α) :=
  match x.expr with
  | .running ⟨_,[],_,_,f :: cs,fs⟩ =>
    f.kind.isThrowing = true ∧ ∃ s p, Active m peak k x.store.runtime s p cs fs
  | .running _ => False
  | _ => True

def Invariant {α : Type} (m : Wasm.Module) (peak : Nat → Nat) (k : Nat)
    (s : List Activation) (x : Config α) :=
  Normal m peak k s x ∨ (s.map Activation.bytes).sum ≤ k ∧ Unwinding m peak k x

variable {peak : Nat → Nat} {n : Nat} {p q : Program} {i : Wasm.Instruction} {cs : List ControlFrame}
variable {α : Type} {m : Wasm.Module} {im : Native.Image} {k : Nat}
    {fs : List CallFrame} {s : List Activation} {r : RuntimeEnv α}

theorem Active.fits (h : Active m peak k r s p cs fs) : (s.map Activation.bytes).sum ≤ k := by
  obtain ⟨_, le, _⟩ := h.room
  omega

theorem Invariant.fits {x : Config α} (h : Invariant m peak k s x) : (s.map Activation.bytes).sum ≤ k := by
  rcases h with h | ⟨fits,_⟩
  case inr => exact fits
  unfold Normal at h
  split at h
  · exact h.fits
  · exact h

theorem Active.next (h : Active m peak k r s (i :: p) cs fs) : Active m peak k r s p cs fs := by
  obtain ⟨n, le, code, labels⟩ := h.room
  exact {h with room := ⟨n, le, code.cons.2, labels⟩}

theorem Active.excluded (h : Active m peak k r s (i :: p) cs fs)
    (bad : ∀ n nested, permits peak n nested i = false) : False := by
  obtain ⟨n, _, code, _⟩ := h.room
  exact code.no fun _ => bad _ _

theorem Active.noException {f : ControlFrame} {tag vs}
    (h : Active m peak k r s p (f :: cs) fs)
    (bad : f.kind = .throwing tag vs) : False := by
  obtain ⟨_, _, _, ok, _⟩ := h.room
  rw [bad] at ok
  contradiction

theorem Active.branch {a d : Nat} {vs xs : List Value} {rest}
    (h : Active m peak k r s p cs fs)
    (jump : branchTarget? a d cs vs = some (q, rest, xs)) :
    Active m peak k r s q rest fs := by
  obtain ⟨n, le, _, labels⟩ := h.room
  exact {h with room := ⟨n, le, labels.branch jump⟩}

theorem Active.exit {f : ControlFrame} (h : Active m peak k r s p (f :: cs) fs) :
    Active m peak k r s f.continuation cs fs := by
  obtain ⟨n, le, _, _, _, cont, outer⟩ := h.room
  exact {h with room := ⟨n, le, cont, outer⟩}

theorem Active.enter {f : ControlFrame} (h : Active m peak k r s (i :: p) cs fs)
    (cont : f.continuation = p) (eq : f.body = q) (ok : plain f.kind = true)
    (sub : ∀ n nested, permits peak n nested i = true → nested q = true) :
    Active m peak k r s q (f :: cs) fs := by
  obtain ⟨n, le, code, labels⟩ := h.room
  obtain ⟨⟨d, valid⟩, tail⟩ := code.cons
  have body : Code peak n q := ⟨d, sub _ _ valid⟩
  exact {h with room := ⟨n, le, body, ok, eq.symm ▸ body, cont.symm ▸ tail, labels⟩}

theorem Active.returning {f : CallFrame} (h : Active m peak k r s p cs (f :: fs)) :
    f.returningInstance = r.entry ∧ Active m peak k r s.tail f.continuation f.control fs := by
  obtain ⟨id, room, saved⟩ := h.saved
  exact ⟨id, {h with room, saved}⟩

theorem Active.call {j : Nat} {f : Wasm.Function} {caller : CallFrame}
    (h : Active m peak k r s (.call j :: p) cs fs) (b : Bound m im peak)
    (defined : ¬j < r.currentModule.imports.length)
    (found : r.currentModule.funcs[j - r.currentModule.imports.length]? = some f)
    (same : caller.returningInstance = r.entry) (cont : caller.continuation = p)
    (labels : caller.control = cs) :
    Active m peak k r (nested m im s j :: s) f.body [] (caller :: fs) := by
  rw [h.same] at defined found
  obtain ⟨fits, body⟩ := b.body _ _ (Nat.le_of_not_lt defined) found
  obtain ⟨n, le, code, old⟩ := h.room
  have needed := code.called
  have charged := nested_le m im s j
  exact { h with
    room := ⟨_, by rw [List.map_cons, List.sum_cons]; omega, body, trivial⟩
    saved := ⟨same, by rw [cont, labels]; exact ⟨n, le, code.cons.2, old⟩, h.saved⟩ }

#print axioms Active.call

end LeanExe.X86.Execution.Depth
