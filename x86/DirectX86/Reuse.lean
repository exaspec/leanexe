module

public import DirectX86.Subframe

/-! Reuse a stack reservation across successive calls. The caller needs
readable and writable words, with no assumption that the previous call
restored the contents of its private frame. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

private def packBytes (f : Nat → Byte) : (n : Nat) → BitVec (n*8)
  | 0 => 0
  | n+1 => (f n ++ packBytes f n).cast (by omega)

private theorem lane_pack (f : Nat → Byte) (i n : Nat) (lt : i < n) :
    (packBytes f n).extractLsb' (i*8) 8 = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [packBytes, BitVec.extractLsb'_cast]
    by_cases h : i = n
    · subst i
      exact BitVec.extractLsb'_append_of_eq (k := n) rfl
    · rw [BitVec.extractLsb'_append_of_lt (k := n) (i := i) (w := 8) (by omega)]
      exact ih (by omega)

private def contentsWord (v : MachineView) (p : Nat) : UInt64 :=
  ⟨packBytes (fun i => v.mem.get ((v.kernel.space.lookup .read (p+i)).getD 0)) 8⟩

private theorem reload {v w : MachineView} {X : Setting} {p : Nat} {x : UInt64}
    (kernel : w.kernel = v.kernel)
    (perm : ∀ k : AccessKind, k = .read ∨ k = .write →
      PointsTo v.kernel.space X.footprint v.mem k p (Bits.toBytes x.toBitVec))
    (k : AccessKind) (hk : k = .read ∨ k = .write) :
    PointsTo w.kernel.space X.footprint w.mem k p
      (Bits.toBytes (contentsWord w p).toBitVec) := by
  constructor
  intro i b get
  have lt : i < 8 := List.getElem?_eq_some_iff.mp get |>.choose
  obtain ⟨a, read, _, _⟩ := (perm .read (.inl rfl)).byte i _
    (List.getElem?_eq_getElem (show i < (Bits.toBytes x.toBitVec).length from lt))
  obtain ⟨a', found, _, allows⟩ := (perm k hk).byte i _
    (List.getElem?_eq_getElem (show i < (Bits.toBytes x.toBitVec).length from lt))
  obtain ⟨m, mapped, val⟩ := AddressSpace.mapping_of_address read
  obtain ⟨m', mapped', val'⟩ := AddressSpace.mapping_of_address found
  rw [mapped] at mapped'
  cases mapped'
  rw [val] at val'
  subst a'
  refine ⟨a, by rw [kernel]; exact found, ?_, allows⟩
  change ((List.range 8).map (Bits.lane (packBytes
    (fun j => w.mem.get ((w.kernel.space.lookup .read (p+j)).getD 0)) 8) 8))[i]? = some b at get
  rw [List.getElem?_map, List.getElem?_range lt, Option.map_some, Bits.lane,
    Bits.slice, Bits.zext, BitVec.setWidth_ushiftRight_eq_extractLsb, Nat.mul_comm 8 i,
    lane_pack _ _ _ lt, kernel, read] at get
  exact Option.some.inj get

theorem Cells.reuse {v w : MachineView} {X : Setting} {sp : U64}
    {n start : Nat} {code : List Byte} {ws : Words}
    (old : Cells X start code sp n ws v) (kernel : w.kernel = v.kernel)
    (text : PointsTo w.kernel.space X.footprint w.mem .execute start code) :
    ∃ us, Cells X start code sp n us w :=
  ⟨fun i => contentsWord w (addr sp i).toNat, by rw [kernel]; exact old.apart,
    old.before, old.aligned, old.room, text, fun i lt => reload kernel (old.data i lt)⟩

#print axioms Cells.reuse

end LeanExe.X86.Slot

namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch

theorem Subframe.reuse {e : Disk} {pos len size n : Nat} {X : Setting} {v w : MachineView}
    {start top : Nat} {sp low base p floor : U64} {saves scratch : Words}
    (mapped : Subframe e pos len size n X v start sp low base p saves scratch)
    (writes : NestedMemory X floor top p v w) (code : start + len ≤ floor.toNat) :
    ∃ save' tmp', Subframe e pos len size n X w start sp low base p save' tmp' := by
  have held := writes.keep mapped.reserved.text
    (.inl (by rw [Disk.codeSliceLength]; exact code))
    (.inl (by rw [Disk.codeSliceLength]; exact mapped.codeField))
  obtain ⟨save', saved⟩ := mapped.returnStack.reuse writes.kernel held
  obtain ⟨tmp', fresh⟩ := mapped.reserved.reuse writes.kernel held
  exact ⟨save', tmp', saved, fresh, mapped.adjacent, mapped.alloc, mapped.stack,
    mapped.field, mapped.codeField⟩

#print axioms Subframe.reuse

end LeanExe.X86.Link
