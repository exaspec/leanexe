module

public import DirectX86.ControlSpan

/-! Sequential composition of regions with a balanced operand stack. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

variable {α : Type} {X : Setting} {base n off k stop mid fuel : Nat} {sp : U64}
  {text : List Byte} {a : IntRegs} {v : MachineView} {ws : Words}
  {m : Module} {host : HostEnv α} {st : Store α} {p q : Program} {Q : Post α}

def Ready (X : Setting) (base : Nat) (text : List Byte) (sp : U64) (n k off : Nat)
    (st : Store α) (a : IntRegs) (v : MachineView) : Invariant α :=
  fun t s b w => t = st ∧ ∃ ws, s = frame k 0 ws ∧ Arrived X base text sp n ws off a v b w

def Finished (I : Invariant α) : Post α
  | .Fallthrough t u => I t u
  | _ => fun _ _ => False

theorem Arrived.trans {b c : IntRegs} {w z : MachineView} {us : Words} {dst : Nat}
    (h : Arrived X base text sp n ws off a v b w)
    (j : Arrived X base text sp n us dst b w c z) :
    Arrived X base text sp n us dst a v c z :=
  ⟨j.1, h.2.1.trans j.2.1, h.2.2.trans j.2.2⟩

def RunsTo (text : List Byte) (k n off stop : Nat) (p : Program) : Prop :=
  ∀ {α : Type} {X : Setting} {base : Nat} {sp : U64} {a : IntRegs} {v : MachineView}
    {ws : Words} {m : Module} {host : HostEnv α} {st : Store α} {fuel : Nat},
    At X base text sp n ws off a v →
    Follows X (exec (fuel+1) m st (frame k 0 ws) p host)
      (Finished (Ready X base text sp n k stop st a v)) a v

theorem RunsTo.then_run (h : RunsTo text k n off mid p)
    (start : At X base text sp n ws off a v)
    (next : ∀ us b w, Arrived X base text sp n us mid a v b w →
      Follows X (exec (fuel+1) m st (frame k 0 us) q host) Q b w) :
    Follows X (exec (fuel+1) m st (frame k 0 ws) (p ++ q) host) Q a v := by
  refine Follows.append (next := Ready X base text sp n k mid st a v) ?_ ?_
  · refine (h start).bind ?_
    intro c b w post
    cases c with
    | Fallthrough => exact .done post
    | _ => exact False.elim post
  · rintro _ _ b w ⟨rfl, us, rfl, arrived⟩
    exact next us b w arrived

theorem RunsTo.append (h : RunsTo text k n off mid p) (j : RunsTo text k n mid stop q) :
    RunsTo text k n off stop (p ++ q) := by
  intro α X base sp a v ws m host st fuel start
  refine h.then_run start ?_
  intro us b w atB
  refine (j atB.1).bind ?_
  intro c d z post
  cases c with
  | Fallthrough =>
    obtain ⟨eq, vs, shape, endState⟩ := post
    exact .done ⟨eq, vs, shape, atB.trans endState⟩
  | _ => exact False.elim post

theorem RunsTo.linear {e : Linear.Effect} (run : Linear.analyze k n 0 p = some e)
    (height : e.height = 0) (ok : sliceOK text off e.code = true) :
    RunsTo text k n off (off + e.code.length) p := by
  intro α X base sp a v ws m host st fuel start
  rw [← List.append_nil p]
  refine span run ok start ?_
  intro us b w arrived
  rw [height, exec]
  exact fun _ => .done ⟨rfl, us, rfl, arrived⟩

theorem RunsTo.anyFuel (h : RunsTo text k n off stop p)
    (start : At X base text sp n ws off a v) :
    Follows X (exec fuel m st (frame k 0 ws) p host)
      (Finished (Ready X base text sp n k stop st a v)) a v := by
  intro ends
  have eq := exec_fuel_mono (Nat.le_succ fuel) ends
  rw [← eq]
  exact h start (by rw [eq]; exact ends)

#print axioms RunsTo.then_run
#print axioms RunsTo.append
#print axioms RunsTo.linear
#print axioms RunsTo.anyFuel

end LeanExe.X86.Native.Control
