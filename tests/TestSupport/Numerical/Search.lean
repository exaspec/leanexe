module

public import TestSupport.Numerical.Visit

@[expose] public section

open Wasm LeanExe.Runtime LeanExe.ProofKit

namespace Performance.Depth.Alloc
open FixedArraySearch

def iteration := body 1 (FixedArrayReuse.program 1 1)

private theorem gate (f : Nat) (m : Module) (env : HostEnv Unit) (s : Store Unit)
    (bytes need prev ptr cap next result : UInt64) (p : Program) :
    let l := slots bytes need prev ptr cap next result
    exec (f+1) m s l (guardProgram 1 ++ p) env =
      if ptr = 0 ∨ result ≠ 0 then .Break 1 s l else exec (f+1) m s l p env := by
  by_cases empty : ptr = 0
  · simp [guardProgram, slots, frame, exec, execOne.eq_def, Locals.get, empty]
  by_cases found : result = 0 <;>
    simp [guardProgram, slots, frame, exec, execOne.eq_def, Locals.get, empty, found]

theorem decision (f : Nat) (m : Module) (env : HostEnv Unit) (s : Store Unit)
    (bytes need prev ptr cap next result : UInt64) :
    let l := slots bytes need prev ptr cap next result
    exec (f+1) m s l iteration env =
      if ptr = 0 ∨ result ≠ 0 then .Break 1 s l
      else exec (f+1) m s l (visit ++ [.br 0]) env :=
  gate f m env s bytes need prev ptr cap next result _

theorem stop (m : Module) (env : HostEnv Unit) (s : Store Unit)
    (bytes need prev ptr cap next result : UInt64)
    (test : ptr = 0 ∨ result ≠ 0) {f : Nat} (fuel : 2 ≤ f) :
    Exit [] (execOne f m s (slots bytes need prev ptr cap next result) (.loop 0 0 iteration) env) := by
  obtain ⟨f,rfl⟩ : ∃ n, f = n + 2 := ⟨_, (Nat.sub_add_cancel fuel).symm⟩
  rw [execOne_loop_succ, decision, ite_eq_left test]
  exact show Holds [] _ from by simp [Holds]

theorem search (m : Module) (env : HostEnv Unit) (s : Store Unit)
    {head : UInt64} (hg : s.globals.globals[1]? = some (.i64 head))
    (bytes need prev cap next : UInt64) {nodes : List FreeNode}
    (h : FreeListAt s.mem nodes) (hp : Linked s prev) {f : Nat}
    (fuel : nodes.length + 4 ≤ f) :
    Exit [] (execOne f m s (slots bytes need prev (freeHead nodes) cap next 0)
      (.loop 0 0 iteration) env) := by
  induction nodes generalizing prev cap next f with
  | nil => exact stop _ _ _ _ _ _ _ _ _ _ (.inl rfl) (by omega)
  | cons node rest ih =>
    have nonzero := h.head_ne_zero
    have link := linked h
    have tail : FreeListAt s.mem rest := by cases h; assumption
    rw [List.length_cons] at fuel
    obtain ⟨n,rfl⟩ : ∃ n, f = n + 2 := ⟨f-2,by omega⟩
    rw [execOne_loop_succ, decision, ite_eq_right (by simp [nonzero]), exec_append_match]
    let Q : Assertion Unit := fun r =>
      (∃ t v, v ≠ 0 ∧ r = .Fallthrough t
        (slots bytes need prev node.root node.capacity (freeHead rest) v)) ∨
      r = .Fallthrough s (slots bytes need node.root (freeHead rest) node.capacity (freeHead rest) 0)
    have reached := visit_bound.applyWp (visit_spec m env h hp hg bytes need cap next Q
      (fun t v hv => .inl ⟨t,v,hv,rfl⟩) (.inr rfl)) (f := n+1) (by omega)
    change _ ∨ _ at reached
    simp only [freeHead] at nonzero ⊢
    rcases reached with ⟨t,v,hv,hit⟩ | miss
    · rw [hit]
      simp only [exec, execOne.eq_def (inst := .br 0)]
      exact stop m env t bytes need prev node.root node.capacity (freeHead rest) v
        (.inr hv) (by omega)
    · rw [miss]
      simp only [exec, execOne.eq_def (inst := .br 0)]
      exact ih node.root node.capacity (freeHead rest) tail link (by omega)

#print axioms search

end Performance.Depth.Alloc
