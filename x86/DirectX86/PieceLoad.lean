module

public import DirectX86.PieceValue
public import DirectX86.CrossPage

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

variable {s : WpEnv} {x : InstrState} {n k : Nat} {loc : Loc} {ps qs : List Piece}
variable {r : Regs} {w : Nat} {p : U64} {v : Bits w}

theorem readPieces {P : List (Bits w) → InstrState → Prop}
    (grant : s.space.Permits .read (ps.flatMap Piece.loc))
    (stable : ∀ a ∈ ps.flatMap Piece.loc, s.footprint.stable a)
    (k : P (ps.map (field w x.mem)) x) :
    s.Wp (Prog.mapM (Physical.loadPiece w) ps) x P := by
  induction ps generalizing P with
  | nil => exact k
  | cons p ps ih =>
    rw [List.flatMap_cons] at grant stable
    rw [Prog.mapM]
    refine .bind ?_
    refine ⟨trivial, .inl ⟨fun a ha => grant a (List.mem_append_left _ ha), fun seen same => ?_⟩⟩
    have read := Contents.read_congr (t := seen) (u := x.mem) (loc := p.loc)
      (8*p.loc.length) (fun a ha => same a (stable a (List.mem_append_left _ ha)))
    have identity : Bits.zext w (seen.read (8*p.loc.length) p.loc) <<< (8*p.offset) =
        field w x.mem p := by rw [read, read_fits]; rfl
    change s.Wp (do
      let bs ← Prog.mapM (Physical.loadPiece w) ps
      pure ((Bits.zext w (seen.read (8*p.loc.length) p.loc) <<< (8*p.offset)) :: bs)) x P
    rw [identity]
    refine .bind (ih (fun a ha => grant a (List.mem_append_right _ ha))
      (fun a ha => stable a (List.mem_append_right _ ha)) ?_)
    exact k

theorem readAll {cpu : CpuModel} {Q}
    (grant : s.space.Permits .read loc)
    (stable : ∀ a ∈ loc, s.footprint.stable a)
    (k : Q (x.mem.read w loc) x) :
    s.Wp (Physical.load cpu .ordinary w loc) x Q := by
  rw [Physical.load]
  refine .bind (split fun ps pieces => ?_)
  have inside (a) := pieces.addresses.mem_iff (a := a)
  rw [Physical.loadPieces]
  refine .bind (readPieces (fun a ha => grant a ((inside a).mp ha))
    (fun a ha => stable a ((inside a).mp ha)) ?_)
  change Q ((ps.map (field w x.mem)).foldl (· ||| ·) 0#w) x
  rwa [pieces.read]

theorem unalignedLoad {Q} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (width : w = 8*n) (pos : 0 < n) (short : n ≤ 8)
    (low : p.toNat + n ≤ 2^47) (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes) (k : Q v r x) :
    s.Runs (Sem.locate .ds p n .read) r x fun l r y => s.Runs (Sem.load w l) r y Q := by
  have size : v.toBytes.length = n := by rw [Encode.length_toBytes]; omega
  refine locate o plain restarts held size pos short low ?_
  rw [← size]
  refine .bind (.done rfl (.lift (readAll permits_loc (fun _ ha => held.allows ha) ?_)))
  rw [Contents.read, held.values, Encode.ofBytes_toBytes (by omega), Encode.zext_self]
  exact k

#print axioms unalignedLoad

end LeanExe.X86.Memory
