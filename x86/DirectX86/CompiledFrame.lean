module

public import DirectX86.CompiledCall
public import DirectX86.CallReject

/-! The short-budget branch applies to every defined function, regardless
of the shape of its body. Get the exact debit from the compiler image. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

def RejectsLinked (exe : Disk) (pos len size charge : Nat) : Prop :=
  ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start m n : Nat}
    {sp base p q balance : U64} {caller args scratch : Words},
    MappedCall exe pos len size n X a v start m sp base p q balance caller args scratch →
    balance.toNat < charge →
    Reaches X (fun b w => w = v ∧ b.rip = (caller 2).toBitVec ∧
      b.gpr = (a.gpr.set .rax 4).set .rsp (a.gpr.get .rsp + 8)) 5 a v

theorem image_frame {text : ByteArray} {m : Wasm.Module} {exe : Disk} {code : Nat}
    {entries : Array Nat} {fn : Wasm.Function} {i : Nat}
    (image : compile m = .ok ⟨text, entries⟩)
    (same : text.data.toList = exe.bytes code text.size)
    (atFn : m.funcs[i]? = some fn) :
    let idx := m.imports.length + i
    let stop := entries[idx+1]?.getD text.size
    ∃ off, entries[idx]? = some off ∧
      off + 59 ≤ stop ∧ stop ≤ text.size ∧
      let size := readWord text (off+34)
      let charge := readWord text (off+1)
      FrameContract fn (extraWords m idx fn) size charge (exe.bytes (code+off) 17)
        (exe.bytes (code+off+17) 21) (exe.bytes (code+(stop-21)) 21) ∧
      RejectsLinked exe (code+off) (stop-off) size charge := by
  have ok := (compile_function image atFn).1
  simp only [Image.frameOK] at ok
  split at ok
  next => contradiction
  next off entry =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop] at ok
    obtain ⟨⟨room, fit⟩, valid⟩ := ok
    let stop := entries[m.imports.length+i+1]?.getD text.size
    change off + 59 ≤ stop at room
    change stop ≤ text.size at fit
    rw [show off + 17 - off = 17 by omega, show off + 38 - (off+17) = 21 by omega,
      show stop - (stop-21) = 21 by omega, same,
      exe.sliceBytes _ _ off 17 (by omega), exe.sliceBytes _ _ (off+17) 21 (by omega),
      exe.sliceBytes _ _ (stop-21) 21 (by omega), ← Nat.add_assoc code off 17] at valid
    have frame := frameContract valid
    refine ⟨off, entry, room, fit, frame, ?_⟩
    intro X a v start m n sp base p q balance caller args scratch mapped short
    exact mapped.reject (by omega) frame.admission short

#print axioms image_frame

theorem Artifacts.compiled_frame {src : ByteArray} {m : Wasm.Module} {obj exe : Disk}
    {entries : Array Nat} {fn : Wasm.Function} {i : Nat}
    (files : Artifacts src m obj exe) (image : compile m = .ok ⟨obj.text, entries⟩)
    (atFn : m.funcs[i]? = some fn) :
    let idx := m.imports.length + i
    let stop := entries[idx+1]?.getD (obj.length 1)
    ∃ code off, locate obj exe .code = some code ∧ entries[idx]? = some off ∧
      off + 59 ≤ stop ∧ stop ≤ obj.length 1 ∧
      let size := readWord obj.text (off+34)
      let charge := readWord obj.text (off+1)
      FrameContract fn (extraWords m idx fn) size charge (exe.bytes (code+off) 17)
        (exe.bytes (code+off+17) 21) (exe.bytes (code+(stop-21)) 21) ∧
      RejectsLinked exe (code+off) (stop-off) size charge := by
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have length : obj.text.size = obj.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← length] at same
  obtain ⟨off, result⟩ := image_frame image same atFn
  refine ⟨code, off, loc, ?_⟩
  simpa only [length] using result

#print axioms Artifacts.compiled_frame

end LeanExe.X86.Link
