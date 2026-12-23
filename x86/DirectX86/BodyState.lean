module

public import DirectX86.StackMap
public import DirectX86.CallerMemory

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot Native FrameContract

def bodyCode (im : Native.Image) (off stop : Nat) :=
  (chunk im (off+38) (stop-(off+59))).map UInt8.toBitVec

def Site.changed (s : Site) (P : Nat → Prop) (i : Nat) := s.localByte i ∨ P i

variable {α : Type} {s : Site} {m : Wasm.Module} {im : Native.Image}
    {X : Setting} {size off stop idx : Nat} {args : List Wasm.Value}
    {a b : IntRegs} {v w : MachineView} {st : Wasm.Store α} {P : Nat → Prop}

def StackMap.scratch (f : StackMap s size) : Region := ⟨f.bp.toNat, size⟩
def StackMap.saves (f : StackMap s size) : Region := ⟨f.sp.toNat, 24⟩
def StackMap.effect (f : StackMap s size) (P : Nat → Prop) (i : Nat) :=
  f.scratch.contains i ∨ P i

structure Allowed (s : Site) (m : Wasm.Module) (P : Nat → Prop) : Prop where
  inside : ∀ i, P i → s.owned m i
  field : clear P s.debit
  stack : clear P s.stack

structure Live (X : Setting) (f : StackMap s size) (start : Nat) (code : List Byte)
    (v : MachineView) (ws : Words) (b : IntRegs) (w : MachineView) : Prop where
  atPC : At X start code f.bp (size/8) ws 0 b w
  df : b.flags.df = false
  instanceReg : b.gpr.get .r12 = s.instancePtr.base
  vectorReg : b.gpr.get .r13 = s.vector
  sourceReg : b.gpr.get .rsi = s.vector
  wrote : Writes X s.localByte v w

structure Leave (X : Setting) (f : StackMap s size) (start len : Nat)
    (P : Nat → Prop) (status : U64) (Q : MachineView → Prop)
    (b : IntRegs) (w : MachineView) (c : IntRegs) (u : MachineView) : Prop where
  rip : c.rip = pc start len
  rsp : c.gpr.get .rsp = f.bp
  instanceReg : c.gpr.get .r12 = s.instancePtr.base
  retained : Retains b c
  df : c.flags.df = false
  result : c.gpr.get .rax = status
  wrote : Writes X (f.effect P) w u
  post : Q u

def Body (X : Setting) (f : StackMap s size) (start : Nat) (code : List Byte)
    (P : Nat → Prop) (status : U64) (Q : MachineView → Prop) (steps : Nat)
    (v : MachineView) : Prop :=
  ∀ ws b w, Live X f start code v ws b w →
    Reaches X (Leave X f start code.length P status Q b w) steps b w

variable {f : StackMap s size}

theorem StackMap.inner (f : StackMap s size) {i} (inside : f.scratch.contains i) :
    s.stack.contains i := by
  have := f.top
  have := f.base
  have := f.bottom
  simp only [Region.contains, scratch, Site.stack] at *
  omega

theorem Placed.stack_debit (h : Placed s m im) : s.stack.apart s.debit := by
  have sep := h.stack (r := s.context) (by simp)
  simp only [Region.apart, Site.debit, Site.context] at *
  omega

theorem Allowed.within (allowed : Allowed s m P) {i} (hit : f.effect P i) :
    s.owned m i := by
  rcases hit with hit | hit
  · exact Site.owns_local (.inl (f.inner hit))
  · exact allowed.inside _ hit

theorem Allowed.budget (allowed : Allowed s m P) (placed : Placed s m im) :
    clear (f.effect P) s.debit := by
  rintro i mem (scratch | other)
  · exact placed.stack_debit.exclude (f.inner scratch) mem
  · exact allowed.field i mem other

theorem Allowed.saves (allowed : Allowed s m P) : clear (f.effect P) f.saves := by
  have := f.top
  have := f.base
  have := f.bottom
  rintro i mem (scratch | other)
  · simp only [Region.contains, StackMap.scratch, StackMap.saves] at *
    omega
  · apply allowed.stack i _ other
    simp only [Region.contains, Site.stack, StackMap.saves] at *
    omega

theorem Live.start (call : Prepared m im idx X s args st a v)
    (fit : off+59 ≤ stop) (limit : stop ≤ im.code.size)
    (atBody : entered a v (s.code+off) size (charge m im idx) f.sp f.field s.budget b w)
    (df : b.flags.df = a.flags.df) :
    ∃ ws, Live X f (s.code+(off+38)) (bodyCode im off stop) v ws b w := by
  obtain ⟨rfl, rip, regs⟩ := atBody
  have wrote := f.liveWrites (X := X) call.placed call.apart a (charge m im idx)
  have := f.base
  have := f.top
  have := f.bottom
  obtain ⟨ws, cells⟩ := call.stack_cells f.bp (size/8) (off+38) (stop-(off+59))
    f.bottom (by omega) f.aligned (by omega)
  refine ⟨ws, ⟨?_, ?_, ?_⟩, df.trans call.df, ?_, ?_, ?_, wrote⟩
  · simpa only [pc, Nat.add_assoc, Nat.add_zero] using rip
  · simp [regs, allocated, Table.get_set, f.alloc]
  · have before := call.placed.before_stack
    have ptr := f.address
    have high := call.placed.before_instance
    have codeLen : (bodyCode im off stop).length = stop-(off+59) :=
      chunk_length _ _ _ (by omega)
    change Cells _ _ (bodyCode im off stop) _ _ _ _ at cells
    have sep := call.placed.stack_debit
    have nonempty := call.placed.nonempty
    have low := call.placed.top
    simp only [Region.apart, Site.stack, Site.debit] at sep nonempty
    exact Outside.entryCells cells (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp [regs, allocated, Table.get_set, call.inst]
  · simp [regs, allocated, Table.get_set, call.arg]
  · simp [regs, allocated, Table.get_set, call.arg]

#print axioms Live.start

end LeanExe.X86.Execution
