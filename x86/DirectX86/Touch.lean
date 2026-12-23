module

public import DirectX86.Increment

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot

def touchOK (code : List Byte) :=
  incrementOK code &&
  Global.setOK code 94 0 1 &&
  checkFill code 114 1 (.localWord 0) &&
  Copy.saveOK code 130 1 &&
  Copy.exitOK code 142 2 Copy.clear

def touched (s : Site) (X : Setting) (new : UInt64) (w : MachineView) :=
  tableCell s X w new ∧ word X w s.vector.toNat new.toBitVec

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {st : Wasm.Store α} {v w u z : MachineView} {start size idx off : Nat} {code : List Byte}
    {a b : IntRegs} {f : StackMap s size} {ws : Words} {args : List Wasm.Value} {old delta : UInt64}

theorem Prepared.outputCell (call : Prepared m im idx X s args st a v) (room : 0 < s.count)
    (text : start + code.length ≤ s.code + im.code.size) (kernel : w.kernel = v.kernel)
    (atPC : At X start code f.bp (size/8) ws off b w) :
    ∃ y, Cells X start code s.vector 1 (fun _ => y) w ∧ Bounds.Separate f.bp (size/8) s.vector := by
  obtain ⟨_, init⟩ := call.writable 0 room
  obtain ⟨y, now⟩ := init.refresh kernel
  have remote : clear s.localByte ⟨s.vector.toNat, 8⟩ :=
    call.placed.remote (n := s.count) (by simp [Site.args]) room
  exact ⟨UInt64.ofBitVec y, call.placed.one (n := s.count) (by simp [Site.data, Site.args])
    room text now atPC, remote.separate f⟩

theorem writeVector (room : 0 < s.count) (h : Outside X s.vector 1 w u) :
    Writes X s.args.contains w u := by
  apply Writes.of_outside h
  intro j lo hi
  exact ⟨lo, by change j < s.vector.toNat + 8*s.count; omega⟩

theorem Placed.touched {new : UInt64} (h : Placed s m im) (pos : 0 < m.globals.length)
    (first : Execution.tableCell s X w new) (localOnly : Writes X f.scratch.contains w u)
    (write : Writes X s.args.contains u z) (out : word X z s.vector.toNat new.toBitVec) :
    Execution.touched s X new z := by
  refine ⟨write.word (localOnly.word first ?_) ?_, out⟩
  · intro i hit frame
    exact (h.stack (by simp)).exclude (f.inner frame) (Site.first_mem pos hit)
  · intro i hit vector
    exact (h.args (by simp)).exclude vector (Site.first_mem pos hit)

theorem touch (call : Prepared m im idx X s [.i64 delta] st a v)
    (head : st.globals.globals[0]? = some (.i64 old)) (f : StackMap s size)
    (available : 0 < s.count) (room : 2 < size/8)
    (text : start + code.length ≤ s.code + im.code.size) (ok : touchOK code = true) :
    Body X f start code s.outputs 0 (touched s X (delta + old)) 22 v := by
  simp only [touchOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨inc, set⟩, read⟩, save⟩, exit⟩ := ok
  intro ws a₀ w live
  have pos : 0 < m.globals.length := call.data.toShape.length ▸ (List.getElem?_eq_some_iff.mp head).1
  have zero : 0 < size/8 := by omega
  have one : 1 < size/8 := by omega
  refine (increment call live head available room text inc).bind ?_
  rintro b u ⟨us, path, local0, slot1⟩
  have change := Scratch.localWrites live path
  have table := call.placed.table ((path.2.1 _ (by decide) (by decide)).trans live.instanceReg)
    call.data change
  obtain ⟨bank, remote⟩ := call.placed.tableCell call.data head text change path.1
  have sep := remote.separate f
  rw [← show addr s.instancePtr.globals 0 = s.instancePtr.globals by simp [addr, disp, Bits.ofNat]] at sep
  refine (Global.setWord path.1 table bank (by decide : 0 < 1) one sep set).bind ?_
  rintro c t ⟨after, k₁, df₁, post, out⟩
  have counter : tableCell s X t (delta+old) := by rw [← slot1]; exact firstCell post (by decide)
  refine (fillDF (arg := .localWord 0) after zero one read).bind ?_
  rintro d p ⟨loaded, k₂, df₂, tmp⟩
  have globals := writeFirst (s := s) out
  have scratch := scratchWrites (f := f) tmp
  have kernel := scratch.kernel.trans (globals.kernel.trans change.kernel)
  obtain ⟨_, dst, separate⟩ := call.outputCell available text kernel loaded
  have kept := (path.2.1.trans k₁).trans k₂
  have vec := (kept _ (by decide) (by decide)).trans live.vectorReg
  refine (Copy.saveFirst loaded one dst (by decide) vec separate save).bind ?_
  rintro e q ⟨returned, k₃, df₃, saved, tail⟩
  have vector := writeVector available tail
  refine (Copy.exitToRefund returned Copy.clearDF exit).mono ?_
  rintro g z ⟨last, k₄, df₄, result, rfl⟩
  refine leave live last ((kept.trans k₃).trans k₄)
    (df₄.trans (df₃.trans (df₂.trans (df₁.trans path.2.2.1)))) result ?_ ?_
  · exact ((scratchWrites (f := f) path.2.2.2).weaken fun _ e => .inl e).trans
      ((globals.weaken fun _ e => .inr (.inl e)).trans
       ((scratch.weaken fun _ e => .inl e).trans (vector.weaken fun _ e => .inr (.inr e))))
  · apply call.placed.touched pos counter scratch vector
    rw [← local0]
    have resultWord := firstCell saved (by decide)
    exact resultWord

#print axioms touch

end LeanExe.X86.Execution
