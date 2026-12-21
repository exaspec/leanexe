module

public import DirectX86.GlobalForm
public import DirectX86.SlotMatch
public import DirectX86.ChoiceRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open _root_.X86 X86.Demo X86.User Dispatch Slot Bounds Stays
variable {a b c d : Builder} {v : View} {i j : Nat} {ty : ValueType}
    {xs : List UInt8} {instr : U64 → Instr}

theorem Seen.globalDisp
    (seen : Seen v (Native.raw (xs ++ Native.word (8*i))) a () b)
    (small : 8*i < 2^31)
    (enc : ∀ w : Bits 32, xs.map UInt8.toBitVec ++ w.toBytes ∈ Bytes.portable (instr (w.sext 64))) :
    matchesOp (text v.image) a.code.size (xs.length+4) (instr (disp i)) = true ∧
      b.code.size = a.code.size + (xs.length+4) := by
  obtain ⟨code,pos⟩ := seen.raw
  have yes := code.matches (op := instr (disp i)) (by
    rw [List.map_append,Bytes.word_map (by omega),← asDispOfLt small]
    exact enc _)
  rw [List.length_append] at yes pos
  exact ⟨yes,pos⟩

abbrev tableLoad := (Native.raw [0x49,0x8b,0x4c,0x24,24] : Build Unit)

theorem Seen.globalGet (seen : Seen v (Native.global i j false ty) a () b) :
    ∃ p q r, Seen v tableLoad a () p ∧
      matchesOp (text v.image) p.code.size 7 (readData .rax .rcx (disp i)) = true ∧
      q.code.size = p.code.size + 7 ∧ Seen v (Native.narrow ty) q () r ∧
      Seen v (Native.saveA j) r () b := by
  by_cases lt : 8*i < 2^31
  · simp only [Native.global,lt,↓reduceIte,Bool.false_eq_true] at seen
    obtain ⟨_,_,load,rest⟩ := seen.split (raw_t _) (by preserve; apply narrow_t)
    obtain ⟨_,_,get,rest⟩ := rest.split (raw_t _) (by preserve; apply narrow_t)
    obtain ⟨_,_,narrow,save⟩ := rest.split (narrow_t _) (fun _ => saveA_t _)
    obtain ⟨enc,pos⟩ := get.globalDisp (instr := readData .rax .rcx) lt Bytes.globalRead
    exact ⟨_,_,_,load,enc,pos,narrow,save⟩
  · simp only [Native.global,lt,↓reduceIte] at seen
    have bad := seen.run
    contradiction

theorem Seen.globalSet (seen : Seen v (Native.global i j true ty) a () b) :
    ∃ p q, Seen v tableLoad a () p ∧ Seen v (Native.loadA j) p () q ∧
      matchesOp (text v.image) q.code.size 7 (storeAt .rcx .rax (disp i)) = true ∧
      b.code.size = q.code.size + 7 := by
  by_cases lt : 8*i < 2^31
  · simp only [Native.global,lt,↓reduceIte] at seen
    obtain ⟨_,_,load,rest⟩ := seen.split (raw_t _) (by preserve)
    obtain ⟨_,_,read,write⟩ := rest.split (loadA_t _) (fun _ => raw_t _)
    exact ⟨_,_,load,read,write.globalDisp (instr := storeAt .rcx .rax) lt Bytes.globalWrite⟩
  · simp only [Native.global,lt,↓reduceIte] at seen
    have bad := seen.run
    contradiction

#print axioms Seen.globalGet
#print axioms Seen.globalSet

end LeanExe.X86.Native.Interval
