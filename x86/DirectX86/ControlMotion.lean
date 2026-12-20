module

public import DirectX86.ControlGraph

/-! Compose segments containing calls at the fuel of a surrounding
conditional or loop. An incomplete source run conveys no result. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

structure Placement where
  X : Setting
  a : IntRegs
  v : MachineView
  base : Nat
  bp : U64
  low : U64
  p : U64
  balance : U64

variable {α : Type} {m : Module} {im : Native.Image} {e : Disk}
    {pos entry arity k n off mid last height fuel : Nat} {body : List UInt8}
    {b c : IntRegs} {w u : MachineView} {ws us : Words} {L : Placement}
    {host : HostEnv α} {st : Store α} {p q x y : Program} {Q : Post α}

def Placement.valid (l : Placement) (entry arity k n : Nat) (body : List UInt8) :=
  Context l.X l.a (l.base+entry+38) n (Copy.window arity body k) l.bp l.low l.p ∧
  l.base+entry+exitAt arity body < 2^47

abbrev Placement.atPC (l : Placement) (entry arity k n : Nat) (body : List UInt8) :=
  Active l.X l.a l.v (l.base+entry+38) n (Copy.window arity body k) l.bp l.low l.p l.balance

abbrev Placement.reserved (l : Placement) (m : Module) (im : Native.Image) (e : Disk)
    (pos : Nat) (calls : Program) (lim : Depth) :=
  Available m im e pos l.X l.v l.base l.bp l.low l.p l.balance calls lim

def Placement.ready (l : Placement) (entry arity k n : Nat) (body : List UInt8)
    (height off : Nat) (st : Store α) : Invariant α :=
  fun t s b w => t = st ∧ ∃ ws, s = frame k height ws ∧ l.atPC entry arity k n body ws off b w

def Motion (m : Module) (im : Native.Image) (e : Disk) (pos entry arity k n : Nat) (body : List UInt8)
    (off last height : Nat) (prog calls : Program) (lim : Depth := .unlimited) : Prop :=
  ∀ {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} {L : Placement}
    {b : IntRegs} {w : MachineView} {ws : Words},
    lim.allows fuel → L.valid entry arity k n body → L.reserved m im e pos calls lim →
    L.atPC entry arity k n body ws off b w →
    Follows L.X (exec fuel m st (frame k 0 ws) prog host)
      (Finished (L.ready entry arity k n body height last st)) b w

theorem Series.motion (s : Series m im entry arity k n body height last off 0 p)
    (targets : Targets m im e pos p) : Motion m im e pos entry arity k n body off last height p p := by
  intro α host st fuel L b w ws _ ct av start ends
  obtain ⟨vs, extra, source, segment⟩ := s.eval targets ws
  rw [← exec_fuel_mono (show fuel ≤ fuel+extra+1 by omega) ends, source]
  refine (segment ct.1 ct.2 av start).bind ?_
  intro d z final
  exact .done ⟨rfl, vs, rfl, final⟩

variable {lim : Depth}

theorem Motion.then_run (motion : Motion m im e pos entry arity k n body off mid height p x lim) (limit : lim.allows fuel)
    (ct : L.valid entry arity k n body) (av : L.reserved m im e pos x lim)
    (start : L.atPC entry arity k n body ws off b w)
    (next : ∀ vs d z, L.atPC entry arity k n body vs mid d z →
      Follows L.X (exec fuel m st (frame k height vs) q host) Q d z) :
    Follows L.X (exec fuel m st (frame k 0 ws) (p ++ q) host) Q b w := by
  refine Follows.append (next := L.ready entry arity k n body height mid st) ?_ ?_
  · refine (motion limit ct av start).bind ?_
    intro out d z post
    cases out with
    | Fallthrough => exact .done post
    | _ => exact False.elim post
  · rintro _ _ d z ⟨rfl, vs, rfl, atD⟩
    exact next vs d z atD

theorem Available.split (av : L.reserved m im e pos (x ++ y) lim) :
    L.reserved m im e pos x lim ∧ L.reserved m im e pos y lim := by
  obtain ⟨r, cover, backed⟩ := av
  exact ⟨⟨r, fun i h => cover i (List.mem_append_left _ h), backed⟩,
    ⟨r, fun i h => cover i (List.mem_append_right _ h), backed⟩⟩

theorem Targets.split (h : Targets m im e pos (x ++ y)) :
    Targets m im e pos x ∧ Targets m im e pos y :=
  ⟨fun j f mem => h j f (List.mem_append_left _ mem),
    fun j f mem => h j f (List.mem_append_right _ mem)⟩

theorem Motion.append (l : Motion m im e pos entry arity k n body off mid 0 p x lim)
    (r : Motion m im e pos entry arity k n body mid last height q y lim) :
    Motion m im e pos entry arity k n body off last height (p ++ q) (x ++ y) lim := by
  intro α host st fuel L b w ws limit ct av start
  obtain ⟨left, right⟩ := Available.split av
  exact l.then_run limit ct left start fun _ _ _ here => r limit ct right here

theorem move (ct : L.valid entry arity k n body) (live : L.atPC entry arity k n body ws off b w)
    (part : Arrived L.X (L.base+entry+38) (Copy.window arity body k) L.bp n us last b w c u) :
    L.atPC entry arity k n body us last c u := by
  obtain ⟨here, regs, writes⟩ := part
  exact ⟨here, (regs .r12 (by decide) (by decide)).trans live.ctx,
    (regs .r13 (by decide) (by decide)).trans live.dst, live.regs.trans regs.retains,
    live.writes.post writes ct.1.depth (Nat.le_refl _), writes.field live.field ct.1.apart⟩

#print axioms Series.motion
#print axioms Motion.append
#print axioms move

end LeanExe.X86.Native.Control
