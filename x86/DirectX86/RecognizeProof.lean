module

public import DirectX86.Recognize
public import DirectX86.StackFunction

/-! Reconstruct the exact instruction stream from a successful parse. -/

@[expose] public section

open X86.Demo
namespace LeanExe.X86.Slot

def flatten : List Expr → Wasm.Program
  | [] => []
  | e :: rest => flatten rest ++ e.program

theorem combine_program (op : BinOp) {s u : List Expr} (h : combine op s = some u) :
    flatten u = flatten s ++ [source op] := by
  unfold combine at h
  split at h
  · cases h
    simp [flatten, Expr.program, List.append_assoc]
  · contradiction

theorem parseStep_program {s u : List Expr} {i : Wasm.Instruction} (h : parseStep s i = some u) :
    flatten u = flatten s ++ [i] := by
  unfold parseStep at h
  split at h
  · cases h; rfl
  · cases h; rfl
  all_goals first | contradiction | exact combine_program _ h

theorem fold_program {s u : List Expr} {body : Wasm.Program}
    (h : body.foldlM parseStep s = some u) : flatten u = flatten s ++ body := by
  induction body generalizing s with
  | nil =>
    change some s = some u at h
    cases h
    simp
  | cons i rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid, step, tail⟩ := Option.bind_eq_some_iff.mp h
    rw [ih tail, parseStep_program step, List.append_assoc, List.singleton_append]

theorem recognized {fn : Wasm.Function} {t : Expr} (h : recognize fn = some t) :
    Signature fn fn.params.length t := by
  unfold recognize at h
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  next ok =>
    obtain ⟨stack, fold, more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, fold', head⟩ := Option.bind_eq_some_iff.mp more
    split at head
    next e =>
      cases head
      have eq := fold_program fold'
      simp only [flatten, List.nil_append] at eq
      exact ⟨ok.1.1.2, List.isEmpty_iff.mp ok.1.2, ok.2, eq.symm⟩
    next => contradiction
  next => contradiction

#print axioms recognized

end LeanExe.X86.Slot
