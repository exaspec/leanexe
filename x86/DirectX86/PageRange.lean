module

public import DirectX86.FrameBranch

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Stays
variable {a b : Builder} {v : View} {i : Nat}

def pageTest : List UInt8 :=
  [0x89,0xc0,0x49,0x8b,0x4c,0x24,8,0x48,0x01,0xc8,0x49,0x3b,0x44,0x24,16]

def recordPages : List UInt8 := [0x49,0x89,0x44,0x24,8,0x48,0x89,0xc8]

def failGrow : List UInt8 := [0xb8,0xff,0xff,0xff,0xff]

theorem Seen.pageCount (h : Seen v (Native.pages i false) a () b) :
    ∃ p, Seen v (Native.raw [0x49,0x8b,0x44,0x24,8]) a () p ∧
      Seen v (Native.saveA i) p () b := by
  simp only [Native.pages,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,_,op,save⟩ := h.split (raw_t _) (fun _ => saveA_t _)
  exact ⟨_,op,save⟩

theorem Seen.growth (h : Seen v (Native.pages i true) a () b) :
    ∃ (start read test write jump label fail endFail save : Builder) (error done : Label),
      start.code.size = a.code.size ∧
      Seen v (Native.loadA i) start () read ∧ Seen v (Native.raw pageTest) read () test ∧
      Seen v (Native.jcc 7 error) test () write ∧ LabelAt v error fail.code.size ∧
      Seen v (Native.raw recordPages) write () jump ∧ Seen v (Native.jump done) jump () label ∧
      LabelAt v done save.code.size ∧ Seen v (Native.raw failGrow) fail () endFail ∧
      endFail.code.size = save.code.size ∧ Seen v (Native.saveA i) save () b := by
  simp only [Native.pages,↓reduceIte] at h
  obtain ⟨error,_,get,rest⟩ := h.split fresh_t (by preserve)
  obtain ⟨done,_,fresh,rest⟩ := rest.split fresh_t (by preserve)
  obtain ⟨_,_,load,rest⟩ := rest.split (loadA_t _) (by preserve)
  obtain ⟨_,_,test,rest⟩ := rest.split (raw_t _) (by preserve)
  obtain ⟨_,_,branch,rest⟩ := rest.split (jcc_t _ _) (by preserve)
  obtain ⟨_,_,write,rest⟩ := rest.split (raw_t _) (by preserve)
  obtain ⟨_,_,jump,rest⟩ := rest.split (jump_t _) (by preserve)
  obtain ⟨_,_,mark₁,rest⟩ := rest.split (mark_t _) (by preserve)
  obtain ⟨_,_,fail,rest⟩ := rest.split (raw_t _) (by preserve)
  obtain ⟨_,_,mark₂,save⟩ := rest.split (mark_t _) (fun _ => saveA_t _)
  refine ⟨_,_,_,_,_,_,_,_,_,error,done,fresh.fresh.2.trans get.fresh.2,load,test,branch,?_,
    write,jump,?_,fail,mark₂.mark.2.symm,save⟩
  · rw [mark₁.mark.2]
    exact mark₁.mark.1
  · rw [mark₂.mark.2]
    exact mark₂.mark.1

#print axioms Seen.growth

end LeanExe.X86.Native.Interval
