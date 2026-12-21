module

public import DirectX86.StringAddress
public import DirectX86.PieceValue

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

variable {s : WpEnv} {x : InstrState} {m : Contents} {r : Regs} {i k : Nat} {atom : Atomicity}
    {cpu : CpuModel} {writing : Bool} {p v : U64} {loc : Loc} {ps : List Piece}

def Width (atom : Atomicity) : Prop := atom = .ordinary ∨ atom = .bytewise

theorem atomicity {op : StringOp} (h : (str op).single = false) :
    Observes s m r Width (str op).atomicity := by
  rw [StringInstr.atomicity, h]
  refine (Observes.shows _).seq fun b _ => .pure ?_
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem permute {α : Type} (xs : List α) (passes : α → α → Bool) :
    Reads s m (fun ys => ys.Perm xs) false (Prog.reorder passes xs) := by
  induction xs with
  | nil => exact .done .nil
  | cons a xs ih =>
    rw [Prog.reorder]
    refine ih.seq fun later perm => upto.seq fun i _ =>
      .done (List.perm_cons_append_cons a ?_).symm
    rw [List.take_append_drop]
    exact perm.symm

theorem arrange (width : Width atom) (ps : List Piece) :
    Reads s m (fun ys => ys.Perm ps) false (Physical.arrange atom writing ps) := by
  rcases width with rfl|rfl
  · change Reads _ _ _ _ (Prog.shuffle _ ps)
    rw [Prog.shuffle,Prog.reorders]
    split
    · exact .done .rfl
    · refine .choice fun b _ => ?_
      cases b
      · exact .done .rfl
      · exact permute _ _
  · exact permute _ _

theorem grain (width : Width atom) (skew size : Nat) :
    Reads s m (fun _ => True) false (Physical.grain atom writing skew size) := by
  rcases width with rfl|rfl
  · rw [Physical.grain]
    refine .choice fun b _ => ?_
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Prog.showsIf]
      split
      · exact .choice fun _ _ => .done trivial
      · exact .done trivial
    · simp only [↓reduceIte, Physical.fineGrain, Physical.words,bind_assoc]
      exact .choice fun _ _ => .done trivial
  · exact .done trivial

theorem divide (width : Width atom) (writing : Bool) :
    Reads s m (fun ps => Pieces ps loc) false (Physical.split cpu atom writing ⟨0,loc⟩) := by
  rw [Physical.split,Physical.tears]
  cases Physical.tearing cpu atom (loc.headD 0) loc.length with
  | none => exact .done ⟨_,.rfl,Partition.one loc 0⟩
  | some d =>
    refine .choice fun b _ => ?_
    cases b
    · exact .done ⟨_,.rfl,Partition.one loc 0⟩
    · refine (grain width _ _).seq fun f _ => ?_
      exact (arrange width _).mono fun _ perm => ⟨_,perm,Partition.cut _ _⟩

theorem single_field {piece : Piece}
    (grant : s.space.Permits .read piece.loc)
    (stable : ∀ a ∈ piece.loc, s.footprint.stable a) :
    Reads s m (· = field 64 m piece) false (Physical.loadPiece 64 piece) := by
  refine .ask (replies := fun bits b =>
    b = false ∧ Bits.zext 64 bits <<< (8*piece.offset) = field 64 m piece) ?_ ?_
  · intro x eq plain
    refine ⟨trivial, fun _ k => .inl ⟨grant,fun seen same => k _ false ⟨rfl,?_⟩⟩⟩
    rw [eq] at same
    have read := Contents.read_congr (t := seen) (u := m) (loc := piece.loc)
      (8*piece.loc.length) (fun a ha => same a (stable a ha))
    change Bits.zext 64 (seen.read (8*piece.loc.length) piece.loc) <<< (8*piece.offset) = _
    rw [read,read_fits]
    rfl
  · rintro bits _ ⟨rfl,eq⟩
    exact .done eq

theorem fields (grant : s.space.Permits .read (ps.flatMap Piece.loc))
    (stable : ∀ a ∈ ps.flatMap Piece.loc, s.footprint.stable a) :
    Reads s m (· = ps.map (field 64 m)) false (Prog.mapM (Physical.loadPiece 64) ps) := by
  induction ps with
  | nil => exact .done rfl
  | cons p ps ih =>
    rw [List.flatMap_cons] at grant stable
    rw [Prog.mapM]
    refine (single_field (fun a ha => grant a (List.mem_append_left _ ha))
      (fun a ha => stable a (List.mem_append_left _ ha))).bind ?_
    exact (ih (fun a ha => grant a (List.mem_append_right _ ha))
      (fun a ha => stable a (List.mem_append_right _ ha))).bind (.done rfl)

theorem load (width : Width atom) (h : WordAt s m .read p v) :
    Observes s m r (· = v) (Sem.loadAs atom 64 (block s .read p)) := by
  refine Observes.bind (.done (v := s.env.cpu) rfl rfl) (.lift ?_)
  rw [Physical.load]
  refine (divide width _).seq fun ps pieces => ?_
  rw [Physical.loadPieces]
  refine (fields (fun a ha => permits_loc a (pieces.addresses.mem_iff.mp ha))
    (fun a ha => h.held.allows (pieces.addresses.mem_iff.mp ha))).bind (.done ?_)
  rw [pieces.read, Contents.read, show (block s .read p).map m.get = v.toBytes from h.held.values,
    Encode.ofBytes_toBytes (by decide),Encode.zext_self]

#print axioms divide
#print axioms load

end LeanExe.X86.Memory.String
