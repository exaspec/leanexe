module

public import DirectX86.PartOrder

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

variable {s : WpEnv} {m : Contents} {i : Nat} {buf : List U64} {ps : List Piece} {p : Piece}

def requests (i : Nat) (write : Bool) (ps : List Piece) : List MovePart :=
  ps.map fun piece => ⟨i,write,piece⟩

theorem current (lt : i < buf.length) (v : U64) : value (buf.set i v) i = v := by
  simp [value,List.getD_eq_getElem?_getD,lt]

theorem keep_current (lt : i < buf.length) : buf.set i (value buf i) = buf := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    by_cases eq : i = j
    · subst j
      simp [value,List.getD_eq_getElem?_getD,lt]
    · simp [eq]

theorem gather_fields (ps : List Piece) (lt : i < buf.length) :
    (requests i false ps).foldl serve ⟨m,buf⟩ =
    ⟨m,buf.set i ((ps.map (field 64 m)).foldl (· ||| ·) (value buf i))⟩ := by
  induction ps generalizing buf with
  | nil => simp [requests,keep_current lt]
  | cons p ps ih =>
    simp only [requests,List.map_cons,List.foldl_cons]
    change (requests i false ps).foldl serve
      ⟨m,buf.set i (value buf i ||| field 64 m p)⟩ = _
    rw [ih (by simpa using lt),current lt,List.set_set]

theorem scatter_fields (i : Nat) (ps : List Piece) :
    (requests i true ps).foldl serve ⟨m,buf⟩ =
    ⟨m.write (ps.flatMap (chunk (value buf i))),buf⟩ := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    simp only [requests,List.map_cons,List.foldl_cons,List.flatMap_cons]
    change (requests i true ps).foldl serve ⟨m.write (chunk (value buf i) p),buf⟩ = _
    rw [ih]
    simp only [Contents.write,List.foldl_append]

theorem gather_word {v addr : U64} (lt : i < buf.length) (zero : value buf i = 0#64)
    (word : WordAt s m .read addr v) (pieces : Pieces ps (block s .read addr)) :
    (requests i false ps).foldl serve ⟨m,buf⟩ = ⟨m,buf.set i v⟩ := by
  rw [gather_fields _ lt,zero,pieces.read, Contents.read,
    show (block s .read addr).map m.get = v.toBytes from word.held.values,
    Encode.ofBytes_toBytes (by decide),Encode.zext_self]

theorem scatter_word {v addr w : U64} (apart : s.space.Apart) (full : value buf i = v)
    (word : WordAt s m .write addr w) (pieces : Pieces ps (block s .write addr)) :
    (requests i true ps).foldl serve ⟨m,buf⟩ = ⟨s.space.store m addr.toNat v.toBytes,buf⟩ := by
  have nd : (block s .write addr).Nodup := unique apart word.held
  have len : (block s .write addr).length = 8 := word.length
  have zip : (block s .write addr).place v = (block s .write addr).zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place,Bits.toBytes,len]
  rw [scatter_fields,full,pieces.write nd,zip]
  rfl

#print axioms gather_word
#print axioms scatter_word

end LeanExe.X86.Memory.String
