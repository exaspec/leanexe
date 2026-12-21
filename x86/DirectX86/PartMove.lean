module

public import DirectX86.StringMoves
public import DirectX86.CopyIn
public import DirectX86.PartStep
public import DirectX86.PartSplit

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {m : Contents} {i n : Nat} {p v q w : U64} {kind : AccessKind}
variable {fromPtr : Option U64} {vals ws : Words}
variable {ps : List MovePart} {buf : List U64} {loc : Loc}
open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V : MachineView}
variable {atom : Atomicity} {cpu : CpuModel} {d : DataMove 64}

structure Area (X : Setting) (base : Nat) (code : List Byte) (fromPtr : Option U64) (q : U64)
    (count : Nat) (vals ws : Words) (V : MachineView) : Prop where
  dest : Cells X base code q count ws V
  src : ∀ p, fromPtr = some p → Cells X base code p count vals V ∧
    (p.toNat+8*count ≤ q.toNat ∨ q.toNat+8*count ≤ p.toNat)

structure Mapped (s : WpEnv) (X : Setting) (V : MachineView) : Prop where
  space : s.space = V.kernel.space
  foot : s.footprint = X.footprint

theorem Mapped.word (maps : Mapped s X V) (c : Cells X base code p n ws V) (h : i < n)
    (access : kind = .read ∨ kind = .write) :
    WordAt s V.mem kind (addr p i) (ws i).toBitVec := by
  refine ⟨?_,?_⟩
  · rw [c.address h]
    have := c.room
    omega
  · rw [maps.space,maps.foot]
    exact c.data _ h _ access

namespace Area

theorem update (a : Area X base code fromPtr q count vals ws V) (lt : i < count) (val : UInt64) :
    Area X base code fromPtr q count vals (put ws i val) (updated V q i val) := by
  refine ⟨a.dest.update lt val,fun p hp => ?_⟩
  obtain ⟨cells,disjoint⟩ := a.src p hp
  exact ⟨(a.dest.outside lt val).cells cells a.dest.before disjoint,disjoint⟩

end Area

theorem read_allowed (h : WordAt s m .read p v) {ls : List Piece}
    (pieces : Pieces ls (block s .read p)) : Allowed s (requests i false ls) := by
  intro a ha
  obtain ⟨part,hp,rfl⟩ := List.mem_map.mp ha
  have inside : ∀ b ∈ part.loc, b ∈ block s .read p :=
    fun b hb => pieces.addresses.mem_iff.mp (List.mem_flatMap.mpr ⟨part,hp,hb⟩)
  exact ⟨fun _ hb => permits_loc _ (inside _ hb),fun _ hb => h.held.allows (inside _ hb)⟩

theorem write_allowed (h : WordAt s m .write p v) {ls : List Piece}
    (pieces : Pieces ls (block s .write p)) : Allowed s (requests i true ls) := by
  intro a ha
  obtain ⟨part,hp,rfl⟩ := List.mem_map.mp ha
  have inside : ∀ b ∈ part.loc, b ∈ block s .write p :=
    fun b hb => pieces.addresses.mem_iff.mp (List.mem_flatMap.mpr ⟨part,hp,hb⟩)
  exact ⟨fun _ hb => permits_loc _ (inside _ hb),fun _ hb => h.held.writes _ (inside _ hb)⟩

theorem source_parts (width : Width atom) (range : Area X base code fromPtr q count vals ws V)
    (maps : Mapped s X V) (matchAt : Matches s fromPtr q vals i d)
    (lt : i < count) (fits : i < buf.length) (init : value buf i = Physical.known d.src) :
    Reads s m (fun ls => Allowed s (requests i false ls) ∧
      (requests i false ls).foldl serve ⟨V.mem,buf⟩ = ⟨V.mem,buf.set i (vals i).toBitVec⟩)
      false (Physical.sourcePieces cpu atom d.src) := by
  rcases matchAt.2 with known|⟨p,hp,source⟩
  · rw [known] at init ⊢
    change value buf i = (vals i).toBitVec at init
    refine .done ⟨fun _ h => False.elim (List.not_mem_nil h),?_⟩
    rw [← init,keep_current fits]
    rfl
  · rw [source] at init ⊢
    have w := maps.word (range.src p hp).1 lt (.inl rfl)
    exact (divide width false).mono fun _ pieces => ⟨read_allowed w pieces,gather_word fits init w pieces⟩

theorem move_parts (width : Width atom) (range : Area X base code fromPtr q count vals ws V)
    (maps : Mapped s X V) (matchAt : Matches s fromPtr q vals i d)
    (lt : i < count) (fits : i < buf.length) (init : value buf i = Physical.known d.src) :
    Reads s m (fun ps => Allowed s ps ∧
      ps.foldl serve ⟨V.mem,buf⟩ = ⟨(updated V q i (vals i)).mem,buf.set i (vals i).toBitVec⟩)
      false (Physical.parts cpu atom d i) := by
  rw [Physical.parts,matchAt.1]
  refine (source_parts width range maps matchAt lt fits init).seq fun ls read => ?_
  refine (divide width true).seq fun ts written => .done ⟨?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact read.1 _ h
    · exact write_allowed (i := i) (maps.word range.dest lt (.inr rfl)) written _ h
  · change (requests i false ls ++ requests i true ts).foldl serve _ = _
    rw [List.foldl_append,read.2]
    have apart : s.space.Apart := maps.space.symm ▸ range.dest.apart
    rw [scatter_word apart (current fits _) (maps.word range.dest lt (.inr rfl)) written,
      updated,maps.space]

#print axioms Area.update
#print axioms move_parts

end LeanExe.X86.Memory.String
