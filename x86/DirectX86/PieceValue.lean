module

public import DirectX86.PieceOrder

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {s : WpEnv} {x : InstrState} {n k : Nat} {loc : Loc} {ps qs : List Piece}
variable {m : Contents} {w : Nat}

theorem value_append (l r : List Byte) :
    Encode.valueOf (l ++ r) = Encode.valueOf l ||| (Encode.valueOf r <<< (8 * l.length)) := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Encode.valueOf_lt l), Nat.shiftLeft_eq,
    Nat.mul_comm (Encode.valueOf r)]
  induction l with
  | nil => simp [Encode.valueOf]
  | cons b l ih =>
    change b.toNat + 2^8 * Encode.valueOf (l ++ r) =
      2 ^ (8 * (l.length + 1)) * Encode.valueOf r + (b.toNat + 2^8 * Encode.valueOf l)
    rw [ih, Nat.mul_succ, Nat.pow_add, Nat.left_distrib]
    rw [Nat.mul_comm (2 ^ (8 * l.length)) (2^8), Nat.mul_assoc (2^8)]
    omega

theorem read_append (m : Contents) (l r : Loc) :
    m.read w (l ++ r) = m.read w l ||| (m.read w r <<< (8*l.length)) := by
  rw [Contents.read, List.map_append]
  change BitVec.ofNat w (Encode.valueOf (_ ++ _)) =
    BitVec.ofNat w (Encode.valueOf (l.map m.get)) |||
      (BitVec.ofNat w (Encode.valueOf (r.map m.get)) <<< (8*l.length))
  rw [value_append, BitVec.ofNat_or, List.length_map]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem read_fits (m : Contents) (loc : Loc) :
    Bits.zext w (m.read (8*loc.length) loc) = m.read w loc := by
  have fit : Encode.valueOf (loc.map m.get) < 2 ^ (8 * loc.length) := by
    simpa using Encode.valueOf_lt (loc.map m.get)
  change BitVec.setWidth w (BitVec.ofNat (8 * loc.length) (Encode.valueOf (loc.map m.get))) =
    BitVec.ofNat w (Encode.valueOf (loc.map m.get))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

def field (w : Nat) (m : Contents) (p : Piece) :=
  m.read w p.loc <<< (8*p.offset)

theorem Partition.read (h : Partition ps k loc) (init : Bits w) :
    ((ps.map (field w m)).foldl (· ||| ·) init) = init ||| (m.read w loc <<< (8*k)) := by
  induction h generalizing init with
  | @nil k =>
    change init = init ||| (0#w <<< (8*k))
    simp
  | @cons k ps l r rest ih =>
    rw [List.map_cons, List.foldl_cons, ih, BitVec.or_assoc, read_append,
      BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add,
      Nat.mul_add, Nat.add_comm (8*k)]
    rfl

theorem Pieces.read (h : Pieces ps loc) (m : Contents) (w : Nat) :
    (ps.map (field w m)).foldl (· ||| ·) 0#w = m.read w loc := by
  obtain ⟨qs,perm,part⟩ := h
  rw [(perm.map (field w m)).foldl_eq' (f := (· ||| ·)) ?_, part.read]
  · simp
  · intro a _ b _ c
    rw [BitVec.or_assoc, BitVec.or_assoc, BitVec.or_comm a b]

#print axioms Pieces.read

end LeanExe.X86.Memory
