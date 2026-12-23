module

public import DirectX86.StringAddress
public import DirectX86.PieceValue
public import DirectX86.PiecePlace

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

variable {s : WpEnv} {x : InstrState} {m : Contents} {i k : Nat}
    {order : _root_.X86.MoveOrder} {parts rest : List MovePart} {a b : MovePart}
    {buf : List U64} {loc : Loc} {ps : List Piece} {p q : Piece}

structure TransferState where
  mem : Contents
  buf : List U64

def value (buf : List U64) (i : Nat) := buf.getD i 0#64

def serve (z : TransferState) (a : MovePart) : TransferState :=
  let v := value z.buf a.move
  if a.isStore then {z with mem := z.mem.write (chunk v a.piece)}
  else {z with buf := z.buf.set a.move (v ||| field 64 z.mem a.piece)}

theorem different (ne : i ≠ k) (v : U64) : value (buf.set i v) k = value buf k := by
  simp [value, List.getD_eq_getElem?_getD, ne]

theorem separate_write {a b : Bytes} (sep : ∀ k ∈ a.loc, k ∉ b.loc) :
    (m.write a).write b = (m.write b).write a := by
  refine Table.ext _ _ fun k => ?_
  rw [Contents.get_write,Contents.get_write,Contents.get_write,Contents.get_write]
  by_cases hit : k ∈ a.loc
  · rw [written_outside (sep k hit),written_outside (sep k hit)]
  · rw [written_outside hit,written_outside hit]

theorem separate_field {v : U64} (sep : ∀ k ∈ p.loc, k ∉ q.loc) :
    field 64 (m.write (chunk v q)) p = field 64 m p := by
  refine congrArg (fun t : U64 => t <<< (8*p.offset)) (Contents.read_congr _ fun k hk => ?_)
  rw [Contents.get_write, written_outside (by rw [chunk,Loc.place_loc]; exact sep k hk)]

theorem serve_swap (pass : Physical.passes order a b) (z : TransferState) :
    serve (serve z a) b = serve (serve z b) a := by
  obtain ⟨i,u,p⟩ := a
  obtain ⟨k,v,q⟩ := b
  simp only [Physical.passes, Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at pass
  obtain ⟨⟨ne,_⟩,sep⟩ := pass
  cases u <;> cases v <;> simp only [serve,↓reduceIte,Bool.false_eq_true, different ne, different ne.symm]
  · rw [List.set_comm _ _ ne]
  · have d := overlap_eq_false.mp (show overlap p.loc q.loc = false from sep)
    rw [separate_field d]
  · have d := overlap_eq_false.mp (show overlap p.loc q.loc = false from sep)
    rw [separate_field (p := q) (q := p) (fun k hk mem => d k mem hk)]
  · have d := overlap_eq_false.mp (show overlap p.loc q.loc = false from sep)
    rw [separate_write (by simp only [chunk,Loc.place_loc]; exact d)]

theorem insert_serve (le : k ≤ (parts.takeWhile (Physical.passes order · a)).length)
    (z : TransferState) :
    (parts.take k ++ a :: parts.drop k).foldl serve z = (a :: parts).foldl serve z := by
  induction k generalizing parts z with
  | zero => simp
  | succ k ih =>
    cases parts with
    | nil => simp at le
    | cons b rest =>
      rw [List.takeWhile_cons] at le
      split at le
      · rename_i yes
        rw [List.take_succ_cons,List.drop_succ_cons,List.cons_append,List.foldl_cons,
          ih (by simpa using le),List.foldl_cons,List.foldl_cons,List.foldl_cons,serve_swap yes]
      · simp at le

theorem reorder_serve (order : _root_.X86.MoveOrder) (parts : List MovePart) :
    Reads s m (fun rest => rest.Perm parts ∧ ∀ z, rest.foldl serve z = parts.foldl serve z)
      false (Prog.reorder (Physical.passes order) parts) := by
  induction parts with
  | nil => exact .done ⟨.nil,fun _ => rfl⟩
  | cons a rest ih =>
    rw [Prog.reorder]
    refine ih.seq fun later agree => upto.seq fun i le => .done ⟨?_,fun z => ?_⟩
    · refine (List.perm_cons_append_cons a ?_).symm
      rw [List.take_append_drop]
      exact agree.1.symm
    · rw [insert_serve le,List.foldl_cons,List.foldl_cons,agree.2]

def Authorized (s : WpEnv) (a : MovePart) : Prop :=
  if a.isStore then s.space.Permits .write a.piece.loc ∧ s.footprint.Writes a.piece.loc
  else s.space.Permits .read a.piece.loc ∧ ∀ b ∈ a.piece.loc, s.footprint.stable b

def Allowed (s : WpEnv) (parts : List MovePart) := ∀ a ∈ parts, Authorized s a

theorem perform {Q : Unit → InstrState → Prop} (safe : Allowed s parts)
    (k : Q () {x with mem := (parts.foldl serve ⟨x.mem,buf⟩).mem}) :
    s.Wp (Physical.perform .string buf parts) x Q := by
  induction parts generalizing x buf with
  | nil => exact k
  | cons a rest ih =>
    obtain ⟨i,u,p⟩ := a
    have h := safe _ List.mem_cons_self
    have tail : Allowed s rest := fun b hb => safe b (List.mem_cons_of_mem _ hb)
    cases u
    · obtain ⟨grant,stable⟩ := h
      rw [Physical.perform]
      refine .bind ?_
      refine ⟨trivial,.inl ⟨grant,fun seen same => ?_⟩⟩
      have read := Contents.read_congr (t := seen) (u := x.mem) (loc := p.loc)
        (8*p.loc.length) (fun a ha => same a (stable a ha))
      have identity : Bits.zext 64 (seen.read (8*p.loc.length) p.loc) <<< (8*p.offset) =
          field 64 x.mem p := by rw [read,read_fits]; rfl
      change s.Wp (Physical.perform .string (buf.set i (value buf i |||
        (Bits.zext 64 (seen.read (8*p.loc.length) p.loc) <<< (8*p.offset)))) rest) x Q
      rw [identity]
      exact ih tail k
    · obtain ⟨grant,able⟩ := h
      rw [Physical.perform]
      refine .bind ?_
      refine ⟨?_,?_,ih tail k⟩
      · intro a ha
        rw [Loc.place_loc] at ha
        exact grant a ha
      · intro a ha
        rw [Loc.place_loc] at ha
        exact able a ha

theorem reordered {Q : Unit → InstrState → Prop} (safe : Allowed s parts)
    (plain : Plain x.saved.user) (rs : s.Restarts x)
    (done : ∀ y : InstrState, y.saved = x.saved → y.mem = (parts.foldl serve ⟨x.mem,buf⟩).mem →
      Q () y) :
    s.Wp (do Physical.perform .string buf (← Prog.reorder (Physical.passes order) parts)) x Q := by
  refine .bind ((reorder_serve _ _).wp rfl plain rs (by simp) ?_)
  rintro ps y ⟨perm,eq⟩ saved same
  refine perform (fun a h => safe a (perm.mem_iff.mp h)) (done _ saved ?_)
  simp only [eq,same]

#print axioms reorder_serve
#print axioms reordered

end LeanExe.X86.Memory.String
