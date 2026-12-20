module

public import DirectX86.ControlMotion
public import DirectX86.ControlSafe

/-! Distinguish normal fallthrough to a local join from a function exit.
A return or function-targeting branch has already transferred control to
the result copy. Each enclosing block consumes one branch level. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

def destination {α : Type} (here endPC : Nat) (labels : List Nat) : Continuation α → Nat
  | .Fallthrough .. => here
  | .Break i .. => labels[i]?.getD endPC
  | _ => endPC

def Delivered (l : Placement) (entry arity k n : Nat) (body : List UInt8)
    (last : Nat) (labels : List Nat) {α : Type} (st : Store α) : Post α :=
  fun out b w => ∃ us, Reply k labels.length st us out ∧
    l.atPC entry arity k n body us (destination last (15*arity+body.length) labels out) b w

def Delivers (m : Module) (im : Native.Image) (e : Disk) (pos entry arity k n : Nat)
    (body : List UInt8) (off last : Nat) (labels : List Nat) (prog calls : Program) (lim : Depth) : Prop :=
  ∀ {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} {L : Placement}
    {b : IntRegs} {w : MachineView} {ws : Words},
    lim.allows fuel → L.valid entry arity k n body → L.reserved m im e pos calls lim →
    L.atPC entry arity k n body ws off b w →
    Follows L.X (exec fuel m st (frame k 0 ws) prog host)
      (Delivered L entry arity k n body last labels st) b w

variable {α : Type} {m : Module} {im : Native.Image} {e : Disk} {lim : Depth}
    {pos entry arity k n off mid last depth fuel : Nat} {body : List UInt8}
    {labels : List Nat} {ws us : Words} {host : HostEnv α} {st : Store α} {p q x y : Program}

theorem Motion.delivers (s : Motion m im e pos entry arity k n body off last 1 p x lim) :
    Delivers m im e pos entry arity k n body off last labels p x lim := by
  intro α host st fuel L b w ws limit ct av start
  refine (s limit ct av start).bind ?_
  intro out d z post
  cases out with
  | Fallthrough =>
    obtain ⟨rfl, vs, rfl, atD⟩ := post
    exact .done ⟨vs, .normal, atD⟩
  | _ => exact False.elim post

theorem Settles.append (left : Safe m k 0 p lim) (right : Settles m k depth q lim) :
    Settles m k depth (p ++ q) lim := by
  intro α host st fuel ws bound ends
  rw [exec_append] at ends ⊢
  have ok : exec fuel m st (frame k 0 ws) p host ≠ .OutOfFuel := by
    intro eq
    rw [eq] at ends
    exact ends rfl
  obtain ⟨us, eq⟩ := left bound ok
  rw [eq] at ends ⊢
  exact right (ws := us) bound ends

theorem Delivers.append (left : Motion m im e pos entry arity k n body off mid 0 p x lim)
    (right : Delivers m im e pos entry arity k n body mid last labels q y lim) :
    Delivers m im e pos entry arity k n body off last labels (p ++ q) (x ++ y) lim := by
  intro α host st fuel L b w ws limit ct av start
  obtain ⟨a, b⟩ := Available.split av
  exact left.then_run limit ct a start fun _ _ _ here => right limit ct b here

theorem Reply.leave_one {out : Continuation α} (done : Reply k (depth+1) st us out) :
    Reply k depth st us (leave 1 [] out) := by
  cases done
  · exact .normal
  · exact .ret
  · rename_i j valid
    cases j with
    | zero => exact .normal
    | succ j => exact .branch (Nat.le_of_succ_le_succ valid)

#print axioms Reply.leave_one
#print axioms Delivers.append

end LeanExe.X86.Native.Control
