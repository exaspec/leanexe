module

public import DirectX86.PiecePlace
public import DirectX86.CrossPage

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {s : WpEnv} {x : InstrState} {n k : Nat} {loc : Loc} {ps qs : List Piece}
variable {r : Regs} {w : Nat} {p : U64} {v : Bits w}

theorem writePieces {P : Unit → InstrState → Prop}
    (grant : s.space.Permits .write (ps.flatMap Piece.loc))
    (able : s.footprint.Writes (ps.flatMap Piece.loc))
    (k : P () { x with mem := x.mem.write (ps.flatMap (chunk v)) }) :
    s.Wp (Prog.forM (Physical.storePiece .plain v) ps) x P := by
  induction ps generalizing x with
  | nil => exact k
  | cons p ps ih =>
    rw [List.flatMap_cons] at grant able
    rw [List.flatMap_cons, Contents.write, List.foldl_append] at k
    rw [Prog.forM]
    refine ⟨?_,?_,ih (fun a ha => grant a (List.mem_append_right _ ha))
      (fun a ha => able a (List.mem_append_right _ ha)) k⟩
    · intro a ha
      rw [Loc.place_loc] at ha
      exact grant a (List.mem_append_left _ ha)
    · intro a ha
      rw [Loc.place_loc] at ha
      exact able a (List.mem_append_left _ ha)

theorem writeAll {cpu : CpuModel} {Q}
    (grant : s.space.Permits .write loc)
    (able : s.footprint.Writes loc)
    (nd : loc.Nodup) (short : w ≤ 64)
    (k : Q () { x with mem := x.mem.write (loc.place v) }) :
    s.Wp (Physical.store cpu .ordinary .plain loc v) x Q := by
  rw [Physical.store]
  refine .bind (split fun ps pieces => ?_)
  have inside (a) := pieces.addresses.mem_iff (a := a)
  have once : Physical.mayRepeat w ps = .ret ps := by
    have small : (64 <ᵇ w) = false := by rw [← Bool.not_eq_true, ltb_iff]; omega
    simp only [Physical.mayRepeat, small, Bool.false_and]
    rfl
  rw [Physical.storePieces, once]
  refine writePieces (ps := ps) (fun a ha => grant a ((inside a).mp ha))
    (fun a ha => able a ((inside a).mp ha)) ?_
  rwa [pieces.write nd]

theorem unalignedStore {old Q} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (width : w = 8*n) (pos : 0 < n) (short : n ≤ 8)
    (low : p.toNat + n ≤ 2^47) (o : Ordinary s.config r) (apart : s.space.Apart)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat old) (size : old.length = n)
    (k : Q () r { x with mem := s.space.store x.mem p.toNat v.toBytes }) :
    s.Runs (Sem.locate .ds p n .write) r x fun l r y => s.Runs (Sem.store l v) r y Q := by
  have length : v.toBytes.length = n := by rw [Encode.length_toBytes]; omega
  refine locate o plain restarts held size pos short low ?_
  have count : (s.space.loc .write p.toNat old.length).length = n := by
    simpa [size] using congrArg List.length held.values
  have zip : (s.space.loc .write p.toNat old.length).place v =
      (s.space.loc .write p.toNat old.length).zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, count, show w / 8 = n by omega]
  rw [← size]
  rw [AddressSpace.store, length, ← size, ← zip] at k
  refine .bind (.done rfl (.lift (writeAll permits_loc held.writes (unique apart held) (by omega) k)))

#print axioms unalignedStore

end LeanExe.X86.Memory
