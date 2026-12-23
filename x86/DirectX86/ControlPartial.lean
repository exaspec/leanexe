module

public import DirectX86.ControlSequence
public import DirectX86.ControlSafe

/-! Native execution of a sequence whose callees may take arbitrarily
many steps. Use the same interpreter fuel as the enclosing function.
Only a returned call can advance the machine to the next interval. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

def ReadyTargets (m : Module) (im : Image) (e : Disk) (pos : Nat) (p : Program) (lim : Depth) : Prop :=
  ∀ j fn, .call (m.imports.length+j) ∈ p → m.funcs[j]? = some fn → lim.live →
    Usable m im e pos j fn lim.child ∧ Returns m (m.imports.length+j) fn.numParams lim.child

variable {lim : Depth} {m : Module} {im : Image} {e : Disk} {pos entry arity k n off height want last : Nat}
    {body : List UInt8} {prog x y : Program}

theorem ReadyTargets.split (h : ReadyTargets m im e pos (x ++ y) lim) :
    ReadyTargets m im e pos x lim ∧ ReadyTargets m im e pos y lim :=
  ⟨fun j f mem => h j f (List.mem_append_left _ mem),
    fun j f mem => h j f (List.mem_append_right _ mem)⟩

private theorem resumePartial {α : Type} {st : Store α} {host : HostEnv α}
    {idx arity h fuel : Nat} {us : Words} {q : Program} (ok : Returns m idx arity lim) (bound : lim.allows fuel)
    (ends : exec (fuel+1) m st (frame k (h+arity) us) (.call idx :: q) host ≠ .OutOfFuel) :
    ∃ z, Yields m idx arity (fromSlot us (k+h)) z lim ∧
      exec (fuel+1) m st (frame k (h+arity) us) (.call idx :: q) host =
      exec (fuel+1) m st (frame k (h+1) (put us (k+h) z)) q host := by
  have ready : run fuel m idx st
      ((arguments arity (fromSlot us (k+h))).reverse ++ Linear.values k us h) host ≠
      .OutOfFuel := by
    intro eq
    simp only [frame, slot_args, exec, execOne.eq_def, eq] at ends
    exact ends rfl
  obtain ⟨z, word, eq⟩ := ok _ _ bound ready
  refine ⟨z, word, ?_⟩
  rw [slot_result, frame, slot_args, exec, execOne.eq_def]
  simp only [eq]

theorem Series.partialRun (s : Series m im entry arity k n body want last off height prog)
    (targets : ReadyTargets m im e pos prog lim)
    {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} {ws : Words}
    (limit : lim.allows fuel) (ends : exec fuel m st (frame k height ws) prog host ≠ .OutOfFuel) :
    ∃ vs, exec fuel m st (frame k height ws) prog host = .Fallthrough st (frame k want vs) ∧
      SegmentRun m im e pos entry arity k n body last off prog ws vs lim := by
  induction s generalizing ws with
  | @done off height pre eff source result bytes finish =>
    obtain ⟨vs, last⟩ := Linear.analyze_ok m source ws
    refine ⟨vs, ?_, ?_⟩
    · rw [← exec_fuel_mono (Nat.le_succ _) ends, ← result]
      exact last.exec fuel st host
    · intro X a b v w base bp low p balance start text ct bound reserve atB
      rw [← finish]
      exact atB.advance ct last.native bytes
  | @mixed off height pre ops q eff source bytes chunk nonempty tail ih =>
    obtain ⟨us, first⟩ := Linear.analyze_ok m source ws
    obtain ⟨ts, step, move⟩ := chunk.run us
    cases fuel with
    | zero =>
      cases pre with
      | cons => simp [exec, execOne.eq_def] at ends
      | nil =>
        cases ops with
        | nil => exact False.elim (nonempty rfl)
        | cons => simp [exec, execOne.eq_def] at ends
    | succ f =>
      have before : exec (f+1) m st (frame k height ws) (pre ++ (ops ++ q)) host =
          exec (f+1) m st (frame k chunk.height ts) q host :=
        (first.wasm f st host (ops ++ q)).trans (step f m st host q)
      rw [before] at ends ⊢
      obtain ⟨vs, rest, native⟩ := ih
        (fun j fn mem => targets j fn (List.mem_append_right _ (List.mem_append_right _ mem))) ends
      refine ⟨vs, rest, ?_⟩
      intro X a b v w base bp low p balance start text ct bound reserve atB
      refine (atB.advance ct first.native bytes).bind ?_
      intro c t atC
      refine (atC.chunk ct move).bind ?_
      exact fun _ _ pc => native ct bound reserve.drop pc
  | @step off height pre idx q eff child h source args fit bytes site tail ih =>
    obtain ⟨us, first⟩ := Linear.analyze_ok m source ws
    cases fuel with
    | zero =>
      cases pre <;> simp [exec, execOne.eq_def] at ends
    | succ f =>
      obtain ⟨live, smaller⟩ := Depth.descend limit
      obtain ⟨callee, ok⟩ := targets child.j child.fn (by rw [← child.index]; simp) child.lookup live
      rw [← child.index] at ok
      have before : exec (f+1) m st (frame k height ws) (pre ++ .call idx :: q) host =
          exec (f+1) m st (frame k eff.height us) (.call idx :: q) host :=
        first.wasm f st host (.call idx :: q)
      rw [args] at before
      rw [before] at ends ⊢
      obtain ⟨z, result, call⟩ := resumePartial ok smaller ends
      rw [call] at ends ⊢
      obtain ⟨vs, rest, native⟩ := ih
        (fun j fn mem => targets j fn (List.mem_append_right _ (List.mem_cons_of_mem _ mem))) ends
      refine ⟨vs, rest, ?_⟩
      intro X a b v w base bp low p balance start text ct bound reserve atB
      refine (atB.advance ct first.native bytes).bind ?_
      intro c t atC
      refine (atC.invoke ct bound reserve live (by simp) child callee fit site result).bind ?_
      intro d u atD
      exact native ct bound reserve.tail atD

#print axioms Series.partialRun

end LeanExe.X86.Native.Control
