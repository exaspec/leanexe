module

public import DirectX86.PageRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Stays
variable {a b : Builder} {v : View} {i : Nat} {d : UInt32} {n : UInt8} {writing : Bool}

def endBytes (d : UInt32) (n : UInt8) : List UInt8 :=
  [0x89,0xc0,0xb9] ++ word d.toNat ++ [0x48,0x01,0xc8,0x48,0x8d,0x48,n]

def compareEnd : List UInt8 := [0x49,0x8b,0x54,0x24,8,0x48,0xc1,0xe2,16,0x48,0x39,0xd1]

def writeBytes (n : UInt8) : List UInt8 :=
  if n == 8 then [0x48,0x89,8] else if n == 4 then [0x89,8] else [0x88,8]

def readBytes (n : UInt8) : List UInt8 :=
  if n == 8 then [0x48,0x8b,0] else if n == 4 then [0x8b,0] else [0x0f,0xb6,0]

def transfer (i : Nat) (n : UInt8) (writing : Bool) : Build Unit :=
  if writing then do loadC (i+1); raw (writeBytes n)
  else do raw (readBytes n); saveA i

theorem Seen.access (h : Seen v (Native.access v.frame i d n writing) a () b) :
    ∃ p q r s t, Seen v (Native.loadA i) a () p ∧
      Seen v (Native.raw (endBytes d n)) p () q ∧ Seen v (Native.raw compareEnd) q () r ∧
      Seen v (Native.jcc 7 v.frame.bounds) r () s ∧
      Seen v (Native.raw [0x49,0x03,0x04,0x24]) s () t ∧ Seen v (transfer i n writing) t () b := by
  unfold Native.access at h
  obtain ⟨_,_,read,rest⟩ := h.split (loadA_t _) (by preserve)
  obtain ⟨_,_,add,rest⟩ := rest.split (raw_t _) (by preserve)
  obtain ⟨_,_,cmp,rest⟩ := rest.split (raw_t _) (by preserve)
  obtain ⟨_,_,br,rest⟩ := rest.split (jcc_t _ _) (by preserve)
  obtain ⟨_,_,ptr,act⟩ := rest.split (raw_t _) (by preserve)
  exact ⟨_,_,_,_,_,read,add,cmp,br,ptr,act⟩

theorem Seen.read (h : Seen v (transfer i n false) a () b) :
    ∃ p, Seen v (Native.raw (readBytes n)) a () p ∧ Seen v (Native.saveA i) p () b := by
  simp only [transfer,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,_,read,save⟩ := h.split (raw_t _) (fun _ => saveA_t _)
  exact ⟨_,read,save⟩

theorem Seen.write (h : Seen v (transfer i n true) a () b) :
    ∃ p, Seen v (Native.loadC (i+1)) a () p ∧ Seen v (Native.raw (writeBytes n)) p () b := by
  simp only [transfer,↓reduceIte] at h
  obtain ⟨_,_,load,write⟩ := h.split (loadC_t _) (fun _ => raw_t _)
  exact ⟨_,load,write⟩

#print axioms Seen.access

end LeanExe.X86.Native.Interval
