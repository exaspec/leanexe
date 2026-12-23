module

public import DirectX86.FixedMemory

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

variable {S : List Sig} {Γ : List Ty} {t : Ty} {e : Elem} {p : Program}

@[x86_code] theorem coerce (h : Nat) (t : Ty) (a b : Mode) (base : Nat) :
    Code (coerceCode h t a b base) := by simp only [coerceCode, x86_code]

@[x86_code] theorem var (h : Nat) (slots : List Slot) (base : Nat) (live : Nat → Bool)
    (x : Var Γ t) : Code (x.code h slots base live) := by simp only [Var.code, x86_code]

@[x86_code] theorem owned (h : Nat) (slots : List Slot) (base : Nat) (live : Nat → Bool)
    (x : Var Γ t) : Code (x.ownedCode h slots base live) := by
  simp only [Var.ownedCode, x86_code]

@[x86_code] theorem ownedArg (h : Nat) (slots : List Slot) (base : Nat) (live : Nat → Bool)
    (x : Expr S Γ t) : Code (x.ownedCode h slots base live) := by
  cases x <;> first | exact nil | exact owned ..

@[x86_code] theorem place (h : Nat) (slots : List Slot) (x : Expr S Γ t) :
    Code (x.placeCode h slots) := by
  induction x with
  | pair _ _ a b => exact append.mpr ⟨a,b⟩
  | var => exact load ..
  | _ => exact nil

@[x86_code] theorem size (slots : List Slot) (live : Nat → Bool) (x : Var Γ (.array e)) :
    Code (x.sizeCode slots live) := by simp only [Var.sizeCode, x86_code]

@[x86_code] theorem room (slots : List Slot) (b : Nat) (live : Nat → Bool)
    (x : Var Γ (.array e)) (ext : Nat) : Code (x.roomCode slots b live ext) := by
  simp only [Var.roomCode, x86_code]

@[x86_code] theorem tagStore (shape : TreeShape) (r : Fin shape.records) (ptr : Nat) :
    Code (shape.tagStoreCode r ptr) := by simp only [TreeShape.tagStoreCode, x86_code]

theorem chain (ptr : Nat) (pairs : List (UInt64 × Program)) :
    Code (dispatchChain (treeTagCode ptr) pairs) ↔ ∀ x ∈ pairs, Code x.2 := by
  induction pairs with
  | nil => simp [dispatchChain, nil]
  | cons head tail ih =>
    cases tail with
    | nil => simp [dispatchChain]
    | cons => rw [List.forall_mem_cons]; simp only [dispatchChain, x86_code, ih]

@[x86_code] theorem dispatch (shape : TreeShape) (ptr : Nat) (f : Fin shape.records → Program) :
    Code (shape.dispatchCode ptr f) ↔ ∀ r, Code (f r) := by
  simp [TreeShape.dispatchCode, chain, TreeShape.tagPairs]

#print axioms dispatch
#print axioms place

end LeanExe.X86.Execution.Sim.Fixed
