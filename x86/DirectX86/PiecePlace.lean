module

public import DirectX86.PieceOrder

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {s : WpEnv} {x : InstrState} {n k : Nat} {loc : Loc} {ps qs : List Piece}
variable {w : Nat} {bytes other : Bytes}

def chunk (v : Bits w) (p : Piece) : Bytes := p.loc.place (v >>> (8*p.offset))

theorem shifted (loc : Loc) (v : Bits w) (k : Nat) :
    loc.place (v >>> (8*k)) = (loc.zipIdx k).map (fun t => (t.1, v.lane 8 t.2)) := by
  apply List.ext_getElem
  · simp [Loc.place]
  · intro i hi hj
    simp only [Loc.place, List.getElem_map, List.getElem_zipIdx, Prod.mk.injEq, true_and]
    simp [Bits.lane, Bits.slice, ← BitVec.shiftRight_add, Nat.add_mul,
      Nat.add_comm, Nat.mul_comm]

theorem Partition.place (h : Partition ps k loc) (v : Bits w) :
    ps.flatMap (chunk v) = loc.place (v >>> (8*k)) := by
  induction h with
  | nil => rfl
  | cons _ ih => rw [List.flatMap_cons, ih, chunk, shifted, shifted, shifted,
      List.zipIdx_append, List.map_append]

theorem write_order (m : Contents) (h : bytes.Perm other) (nd : other.loc.Nodup) :
    m.write bytes = m.write other := by
  have keys : bytes.loc.Perm other.loc := h.map _
  refine Table.ext _ _ fun a => ?_
  by_cases hit : a ∈ bytes.loc
  · obtain ⟨cell,member,rfl⟩ := List.mem_map.mp hit
    exact (Contents.holds_iff.mp (m.holds_write (keys.symm.nodup nd)) cell member).trans
      (Contents.holds_iff.mp (m.holds_write nd) cell (h.mem_iff.mp member)).symm
  · rw [Contents.get_write, Contents.get_write, written_outside hit,
      written_outside (mt keys.mem_iff.mpr hit)]

theorem Pieces.write (h : Pieces ps loc) (nd : loc.Nodup) (v : Bits w) (m : Contents) :
    m.write (ps.flatMap (chunk v)) = m.write (loc.place v) := by
  obtain ⟨qs,perm,part⟩ := h
  apply write_order
  · have := perm.flatMap_right (chunk v)
    simpa [part.place] using this
  · rwa [Loc.place_loc]

theorem unique {space : AddressSpace} {f : Footprint} {m : Contents}
    {kind : AccessKind} {start : Nat} {bs : List Byte}
    (apart : space.Apart) (held : PointsTo space f m kind start bs) :
    (space.loc kind start bs.length).Nodup := by
  induction bs generalizing start with
  | nil => exact .nil
  | cons b bs ih =>
    obtain ⟨a,found,_⟩ := held.head
    rw [List.length_cons, AddressSpace.loc_succ found, List.nodup_cons]
    refine ⟨fun inside => ?_, ih held.tail⟩
    obtain ⟨j,_,other⟩ := AddressSpace.mem_loc inside
    have := apart _ _ _ _ _ found other
    omega

#print axioms Pieces.write

end LeanExe.X86.Memory
