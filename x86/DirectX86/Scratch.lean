module

public import DirectX86.FirstGlobal
public import DirectX86.WordDF
public import DirectX86.BodyExit

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot Bounds

abbrev Scratch (X : Setting) (start : Nat) (code : List Byte) (bp : U64)
    (n : Nat) (us : Words) (off : Nat) (a : IntRegs) (v : MachineView)
    (b : IntRegs) (w : MachineView) : Prop :=
  At X start code bp n us off b w ∧ Keeps a b ∧ b.flags.df = a.flags.df ∧ Outside X bp n v w

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {st : Wasm.Store α} {v w u z : MachineView} {i j n start size off : Nat}
    {a b c : IntRegs} {code : List Byte} {ws us : Words} {bp : U64} {x : UInt64}
    {f : StackMap s size}

theorem Scratch.thenDo (before : Scratch X start code bp n ws i a v b w)
    (step : Scratch X start code bp n us j b w c u) :
    Scratch X start code bp n us j a v c u :=
  ⟨step.1, before.2.1.trans step.2.1, step.2.2.1.trans before.2.2.1,
    before.2.2.2.trans step.2.2.2⟩

theorem scratchWrites (h : Outside X f.bp (size/8) w u) :
    Writes X f.scratch.contains w u := by
  apply Writes.of_outside h
  intro j lo hi
  exact ⟨lo, by change j < f.bp.toNat + size; omega⟩

theorem Scratch.localWrites (a₀ : Live X f start code v ws a w)
    (path : Scratch X start code f.bp (size/8) us i a w b u) :
    Writes X s.localByte v u :=
  a₀.wrote.trans ((scratchWrites (f := f) path.2.2.2).weaken
    (fun _ hit => .inl (f.inner hit)))

def tableCell (s : Site) (X : Setting) (v : MachineView) (x : UInt64) :=
  word X v s.instancePtr.globals.toNat x.toBitVec

theorem Placed.tableCell (h : Placed s m im)
    (d : Data m X s.instancePtr st v s.budget)
    (head : st.globals.globals[0]? = some (.i64 x))
    (text : start + code.length ≤ s.code + im.code.size)
    (path : Writes X s.localByte v w) (atPC : At X start code f.bp (size/8) us off b w) :
    Cells X start code s.instancePtr.globals 1 (fun _ => x) w ∧
    clear s.localByte s.first := by
  have pos : 0 < m.globals.length := d.toShape.length ▸ (List.getElem?_eq_some_iff.mp head).1
  have remote : clear s.localByte s.first := h.remote (n := m.globals.length)
    (q := s.instancePtr.globals) (by simp [Site.globals]) pos
  exact ⟨h.one (n := m.globals.length) (by simp [Site.data, Instance.regions]) pos text
    (path.word (d.first head) remote) atPC, remote⟩

theorem Placed.argumentCell {args : List Wasm.Value} {idx : Nat}
    (h : Placed s m im) (call : Prepared m im idx X s args st a v)
    (arg : args[0]? = some (.i64 x)) (room : 0 < s.count)
    (text : start + code.length ≤ s.code + im.code.size)
    (path : Writes X s.localByte v w) (atPC : At X start code f.bp (size/8) us off b w) :
    Cells X start code s.vector 1 (fun _ => x) w ∧
    clear s.localByte ⟨s.vector.toNat, 8⟩ := by
  have remote : clear s.localByte ⟨s.vector.toNat, 8⟩ :=
    h.remote (n := s.count) (by simp [Site.args]) room
  have first : word X v s.vector.toNat x.toBitVec := call.argument arg room
  exact ⟨h.one (n := s.count) (by simp [Site.data, Site.args]) room text
    (path.word first remote) atPC, remote⟩

theorem writeFirst (h : Outside X (addr s.instancePtr.globals 0) 1 w u) :
    Writes X s.first.contains w u := by
  rw [show addr s.instancePtr.globals 0 = s.instancePtr.globals by simp [addr, disp, Bits.ofNat]] at h
  exact Writes.of_outside h fun _ lo hi => ⟨lo, hi⟩

theorem leave {status : U64} {P : Nat → Prop} {Q : MachineView → Prop}
    (live : Live X f start code v ws a w)
    (exitPC : At X start code f.bp (size/8) us code.length b u) (kept : Keeps a b)
    (df : b.flags.df = a.flags.df) (result : b.gpr.get .rax = status)
    (change : Writes X (f.effect P) w u) (post : Q u) :
    Leave X f start code.length P status Q a w b u :=
  ⟨exitPC.1, exitPC.2.1, (kept _ (by decide) (by decide)).trans live.instanceReg,
    kept.retains, df.trans live.df, result, change, post⟩

#print axioms Placed.tableCell
#print axioms Placed.argumentCell

end LeanExe.X86.Execution
