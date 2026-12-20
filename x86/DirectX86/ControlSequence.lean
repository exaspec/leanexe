module

public import DirectX86.ControlActive

/-! Simultaneous source and machine semantics of a sequence of calls.
The induction result is uniform in initial registers, memory, budget
and placement. Each step gets its callee proof from the compiled image. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

variable {m : Module} {im : Native.Image} {e : Disk} {pos entry arity k n off height want last : Nat}
    {body : List UInt8} {prog : Program}

def SegmentRun (m : Module) (im : Native.Image) (e : Disk) (pos entry arity k n : Nat)
    (body : List UInt8) (last off : Nat) (prog : Program) (ws vs : Words) (lim : Depth := .unlimited) : Prop :=
  ∀ {X : Setting} {a b : IntRegs} {v w : MachineView} {base : Nat}
    {bp low p balance : U64},
    let start := base+entry+38
    let text := Copy.window arity body k
    Context X a start n text bp low p →
    base+entry+exitAt arity body < 2^47 →
    Available m im e pos X v base bp low p balance prog lim →
    Active X a v start n text bp low p balance ws off b w →
    Path X (Active X a v start n text bp low p balance vs last) b w

def Targets (m : Module) (im : Native.Image) (e : Disk) (pos : Nat) (p : Program) : Prop :=
  ∀ j fn, .call (m.imports.length+j) ∈ p → m.funcs[j]? = some fn →
    Callable m im e pos j fn

theorem Available.drop {X : Setting} {v : MachineView} {base : Nat}
    {bp low p balance : U64} {d : Depth} {a b q : Program}
    (av : Available m im e pos X v base bp low p balance (a ++ (b ++ q)) d) :
    Available m im e pos X v base bp low p balance q d := by
  obtain ⟨r, cover, next⟩ := av
  exact ⟨r, fun j h => cover j (List.mem_append_right _ (List.mem_append_right _ h)), next⟩

theorem Series.eval (s : Series m im entry arity k n body want last off height prog)
    (targets : Targets m im e pos prog)
    (ws : Words) :
    ∃ (vs : Words) (extra : Nat),
      (∀ {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α),
        exec (fuel+extra+1) m st (frame k height ws) prog host =
          .Fallthrough st (frame k want vs)) ∧
      SegmentRun m im e pos entry arity k n body last off prog ws vs := by
  induction s generalizing ws with
  | @done off height pre eff source result bytes finish =>
    obtain ⟨vs, last⟩ := Linear.analyze_ok m source ws
    refine ⟨vs, 0, ?_, ?_⟩
    · intro α fuel st host
      have finish : exec (fuel+1) m st (frame k height ws) pre host =
          .Fallthrough st (frame k eff.height vs) := last.exec fuel st host
      rw [result] at finish
      exact finish
    · intro X a b v w base bp low p balance start text ct bound reserve atB
      rw [← finish]
      exact atB.advance ct last.native bytes
  | @mixed off height pre ops q eff source bytes chunk _ tail ih =>
    obtain ⟨us, first⟩ := Linear.analyze_ok m source ws
    obtain ⟨ts, step, move⟩ := chunk.run us
    obtain ⟨vs, extra, rest, native⟩ := ih
      (fun j f h => targets j f (List.mem_append_right _ (List.mem_append_right _ h))) ts
    refine ⟨vs, extra, ?_, ?_⟩
    · intro α fuel st host
      exact (first.wasm (fuel+extra) st host (ops ++ q)).trans
        ((step (fuel+extra) m st host q).trans (rest fuel st host))
    · intro X a b v w base bp low p balance start text ct bound reserve atB
      refine (atB.advance ct first.native bytes).bind ?_
      intro c t atC
      refine (atC.chunk ct move).bind ?_
      exact fun _ _ pc => native ct bound reserve.drop pc
  | @step off height pre idx q eff child h source args fit bytes site tail ih =>
    obtain ⟨us, first⟩ := Linear.analyze_ok m source ws
    have callee := targets child.j child.fn (by rw [← child.index]; simp) child.lookup
    have value : ∃ y, WordResult m idx child.fn.numParams (fromSlot us (k+h)) y ∧
        Continues m idx child.fn.numParams (fromSlot us (k+h)) y := by
      obtain ⟨y, result, cont⟩ := callee.value (fromSlot us (k+h))
      rw [← child.index] at result cont
      exact ⟨y, result, cont⟩
    obtain ⟨y, result, extra, cont⟩ := value
    obtain ⟨vs, more, rest, native⟩ := ih
      (fun j f h => targets j f (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      (put us (k+h) y)
    refine ⟨vs, extra+1+more, ?_, ?_⟩
    · intro α fuel st host
      have before : exec (fuel+(extra+1+more)+1) m st (frame k height ws)
          (pre ++ .call idx :: q) host = exec (fuel+(extra+1+more)+1) m st
            (frame k eff.height us) (.call idx :: q) host :=
        first.wasm (fuel+(extra+1+more)) st host (.call idx :: q)
      rw [args] at before
      have call : exec (fuel+(extra+1+more)+1) m st (frame k (h+child.fn.numParams) us)
          (.call idx :: q) host =
          exec (fuel+(extra+1+more)+1) m st (frame k (h+1) (put us (k+h) y)) q host := by
        rw [slot_result, frame, slot_args, show fuel+(extra+1+more)+1 = fuel+more+extra+2 by omega]
        exact cont (fuel+more) st host _ _ _ _
      rw [before, call, show fuel+(extra+1+more)+1 = fuel+extra+1+more+1 by omega]
      exact rest (fuel+extra+1) st host
    · intro X a b v w base bp low p balance start text ct bound reserve atB
      refine (atB.advance ct first.native bytes).bind ?_
      intro c t atC
      obtain ⟨fuel, done⟩ := result
      have value : Yields m idx child.fn.numParams (fromSlot us (k+h)) y :=
        ⟨Unit, {}, m.initialStore, 0+fuel+1, trivial, done 0 _ _⟩
      refine (atC.invoke ct bound reserve (by intro h; cases h) (by simp) child callee.usable fit site value).bind ?_
      intro d u atD
      exact native ct bound reserve.tail atD

#print axioms Series.eval

end LeanExe.X86.Native.Control
