module

public import DirectX86.ControlPartial
public import DirectX86.ControlReply

/-! A value-producing block or conditional can feed another computation.
Only normal fallthrough executes the suffix. A return or a branch to
an outer label has already transferred control to its destination. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {m : Module} {im : Native.Image} {e : Disk} {lim : Depth}
    {pos entry arity k n off mid last depth : Nat} {body : List UInt8}
    {labels : List Nat} {p q x : Program}

theorem Settles.resume (left : Settles m k depth p lim)
    (tail : Series m im entry arity k n body 1 last mid 1 q)
    (targets : ReadyTargets m im e pos q lim) : Settles m k depth (p ++ q) lim := by
  intro α host st fuel ws limit ends
  rw [exec_append] at ends ⊢
  have ok : exec fuel m st (frame k 0 ws) p host ≠ .OutOfFuel := by
    intro bad
    rw [bad] at ends
    exact ends rfl
  obtain ⟨us, first⟩ := left limit ok
  generalize exec fuel m st (frame k 0 ws) p host = out at first ends ⊢
  cases first with
  | normal =>
    have done : exec fuel m st (frame k 1 us) q host ≠ .OutOfFuel := ends
    obtain ⟨vs, eq, _⟩ := tail.partialRun targets limit done
    refine ⟨vs, ?_⟩
    change Reply _ _ _ _ (exec _ _ _ _ q _)
    rw [eq]
    exact .normal
  | ret => exact ⟨us, .ret⟩
  | branch valid => exact ⟨us, .branch valid⟩

theorem Delivers.resume
    (left : Delivers m im e pos entry arity k n body off mid labels p x lim)
    (tail : Series m im entry arity k n body 1 last mid 1 q)
    (targets : ReadyTargets m im e pos q lim) :
    Delivers m im e pos entry arity k n body off last labels (p ++ q) (x ++ q) lim := by
  intro α host st fuel L b w ws limit ct av start
  obtain ⟨pre, post⟩ := Available.split av
  refine Follows.append (next := L.ready entry arity k n body 1 mid st) ?_ ?_
  · refine (left limit ct pre start).bind ?_
    rintro out d z ⟨us, step, pc⟩
    cases step with
    | normal => exact .done ⟨rfl, us, rfl, pc⟩
    | ret => exact .done ⟨us, .ret, pc⟩
    | branch valid => exact .done ⟨us, .branch valid, pc⟩
  · rintro _ _ d z ⟨rfl, us, rfl, pc⟩ done
    obtain ⟨vs, eq, run⟩ := tail.partialRun targets limit done
    rw [eq]
    refine (run ct.1 ct.2 post pc).bind ?_
    exact fun _ _ here => .done ⟨vs, .normal, here⟩

#print axioms Settles.resume
#print axioms Delivers.resume

end LeanExe.X86.Native.Control
