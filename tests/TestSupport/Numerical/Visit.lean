module

public import TestSupport.Numerical.Slices
public import LeanExe.ProofKit.PartialLoop
public import LeanExe.Runtime.Defs

@[expose] public section

open Wasm LeanExe.Runtime LeanExe.ProofKit

namespace Performance.Depth

theorem Covers.applyWp {p : Program} {n f : Nat} {m : Module} {env : HostEnv Unit}
    {s : Store Unit} {l : Locals} {Q : Assertion Unit}
    (steps : Covers n [] [] p) (h : wp m p Q s l env) (enough : n ≤ f) :
    Q (exec f m s l p env) := by
  apply h.pwp
  intro eq
  have done := steps f enough m s l env (by simp [Holds])
  rw [eq] at done
  exact done

namespace Alloc
open FixedArraySearch

def slots (bytes : UInt64) := frame [.i64 bytes] [] []

def visit : Program :=
  readProgram 1 ++ [.localGet 4, .localGet 1, .geUI64,
    .iff 0 0 (FixedArrayReuse.program 1 1) (advanceProgram 1)]

def Linked (s : Store Unit) (ptr : UInt64) :=
  ptr ≠ 0 → (ptr - 8).toUInt32.toNat + 8 ≤ s.mem.pages * 65536

theorem linked {s : Store Unit} {node : FreeNode} {rest : List FreeNode}
    (h : FreeListAt s.mem (node :: rest)) : Linked s node.root := by
  obtain ⟨lo,hi,room⟩ := h.mem_bounds List.mem_cons_self
  intro _
  rw [Memory.toUInt32_toNat, Memory.toNat_sub_of_le _ _ (by change 8 ≤ _; omega)]
  simp only [UInt64.reduceToNat]
  omega

variable {s : Store Unit} {node : FreeNode} {rest : List FreeNode}
  {head prev : UInt64}

theorem visit_spec (m : Module) (env : HostEnv Unit)
    (heap : FreeListAt s.mem (node :: rest)) (hp : Linked s prev)
    (hg : s.globals.globals[1]? = some (.i64 head))
    (bytes need cap next : UInt64) (Q : Assertion Unit)
    (found : ∀ t r, r ≠ 0 → Q (.Fallthrough t
      (slots bytes need prev node.root node.capacity (freeHead rest) r)))
    (advance : Q (.Fallthrough s
      (slots bytes need node.root (freeHead rest) node.capacity (freeHead rest) 0))) :
    wp m visit Q s (slots bytes need prev node.root cap next 0) env := by
  have full := heap
  cases heap with
  | cons lo hi room _ capacity link _ _ =>
    apply readProgram_spec m env s [.i64 bytes] [] [] 1 rfl need prev node.root node.capacity
      (freeHead rest) 0 cap next lo (by omega) (by omega) capacity link
    simp [wp_simp, frame]
    refine wp_iff_cons rfl ?_
    by_cases fit : need ≤ node.capacity
    · rw [ite_eq_left (by simp [fit])]
      let choice : FreeChoice := ⟨prev, node, freeHead rest, rest⟩
      rw [← List.append_nil (FixedArrayReuse.program 1 1)]
      apply FixedArrayReuse.program_spec m env s [.i64 bytes] [] [] 1 rfl need 0 head 1
        choice hg hp lo hi room fit
      have take : takeFirstFitFrom 0 need (node :: rest) =
          some ⟨0, node, freeHead rest, rest⟩ := by rw [takeFirstFitFrom, ite_eq_left fit]
      have nonzero := reuseRoot_ne_zero full take
      have nz : reuseRoot choice need ≠ 0 := nonzero
      simpa [wp_simp, frame, slots] using found (fixedArrayReuseStore s choice need 1)
        (reuseRoot choice need) nz
    · rw [ite_eq_right (by simp [fit])]
      apply advanceProgram_spec m env s [.i64 bytes] [] [] 1 rfl need prev node.root
        node.capacity (freeHead rest) 0 _ []
      simpa [wp_simp, frame, slots] using advance

set_option maxRecDepth 4096 in
theorem visit_bound : Covers 4 [] [] visit := straight 4 _ rfl

#print axioms visit_spec
#print axioms visit_bound

end Alloc
end Performance.Depth
