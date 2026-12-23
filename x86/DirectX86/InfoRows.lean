module

public import DirectX86.InfoRead

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm.Encoding.Decoder

abbrev Segment := Nat × Bytes
abbrev Import := Bytes × Bytes

structure Function where
  entry : Nat
  params : Bytes
  results : Bytes

structure Export where
  index : Nat
  kind : Nat
  type : Nat
  writable : Nat
  name : Bytes

def putBlob (xs : Bytes) := q xs.length ++ padding xs

def putSegment (s : Segment) := q s.1 ++ putBlob s.2

def readSegment : Parser Segment := do return (← readWord, ← readBlob)

def putFunction (f : Function) := q f.entry ++ (q f.params.length ++
  (q f.results.length ++ padding (f.params ++ f.results)))

def readFunction : Parser Function := do
  let entry ← readWord
  let ps ← readWord
  let rs ← readWord
  let ts ← readPadded (ps+rs)
  return ⟨entry, ts.take ps, ts.drop ps⟩

def putImport (i : Import) := putBlob i.1 ++ putBlob i.2

def readImport : Parser Import := do return (← readBlob, ← readBlob)

def putExport (e : Export) := q e.index ++ (q e.kind ++ (q e.type ++
  (q e.writable ++ putBlob e.name)))

def readExport : Parser Export := do
  return ⟨← readWord, ← readWord, ← readWord, ← readWord, ← readBlob⟩

def Export.Fits (e : Export) :=
  e.index < 256^8 ∧ e.kind < 256^8 ∧ e.type < 256^8 ∧ e.writable < 256^8

theorem q_length (x : Nat) : (q x).length = 8 := by simp [q, le]

theorem read_segment (s : Segment) (off : s.1 < 256^8)
    (size : (putSegment s).length < 256^8) :
    Parses readSegment (putSegment s) s := by
  simp only [putSegment, putBlob, padding, List.length_append] at size
  unfold putSegment readSegment
  refine Parses.bind (read_word off) ?_
  exact Parses.bind_nil (read_blob (bs := s.2) (by omega)) (.pure' _)

theorem read_function (f : Function) (ent : f.entry < 256^8)
    (size : (putFunction f).length < 256^8) :
    Parses readFunction (putFunction f) f := by
  simp only [putFunction, padding, List.length_append] at size
  unfold putFunction readFunction
  refine Parses.bind (read_word ent) ?_
  refine Parses.bind (read_word (n := f.params.length) (by omega)) ?_
  refine Parses.bind (read_word (n := f.results.length) (by omega)) ?_
  have h := read_padded (f.params ++ f.results)
  rw [List.length_append] at h
  refine Parses.bind_nil h ?_
  rw [List.take_left, List.drop_left]
  exact .pure' _

theorem read_import (i : Import) (_ : True) (size : (putImport i).length < 256^8) :
    Parses readImport (putImport i) i := by
  simp only [putImport, putBlob, padding, List.length_append] at size
  unfold putImport readImport
  refine Parses.bind (read_blob (bs := i.1) (by omega)) ?_
  exact Parses.bind_nil (read_blob (bs := i.2) (by omega)) (.pure' _)

theorem read_export (e : Export) (fields : e.Fits) (size : (putExport e).length < 256^8) :
    Parses readExport (putExport e) e := by
  simp only [putExport, putBlob, padding, List.length_append] at size
  unfold putExport readExport
  refine Parses.bind (read_word fields.1) ?_
  refine Parses.bind (read_word fields.2.1) ?_
  refine Parses.bind (read_word fields.2.2.1) ?_
  refine Parses.bind (read_word fields.2.2.2) ?_
  exact Parses.bind_nil (read_blob (bs := e.name) (by omega)) (.pure' _)

end LeanExe.X86.Native.Object.Info
