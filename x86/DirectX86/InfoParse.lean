module

public import DirectX86.InfoRows

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm.Encoding.Decoder

structure Contents where
  pages : Nat
  cap : Nat
  globals : List Nat
  segments : List Segment
  functions : List Function
  imports : List Import
  exports : List Export

def Contents.header (c : Contents) :=
  longs [2, c.pages, c.cap, c.globals.length, c.segments.length, c.imports.length,
    c.functions.length, c.exports.length]

def Contents.bytes (c : Contents) :=
  c.header ++ (c.globals.flatMap q ++ (c.segments.flatMap putSegment ++
    (c.functions.flatMap putFunction ++ (c.imports.flatMap putImport ++ c.exports.flatMap putExport))))

def read : Parser Contents := do
  let 2 ← readWord | malformed "unsupported lx_info version"
  let pages ← readWord
  let cap ← readWord
  let ng ← readWord
  let ns ← readWord
  let ni ← readWord
  let nf ← readWord
  let ne ← readWord
  let globals ← many readWord ng
  let segments ← many readSegment ns
  let functions ← many readFunction nf
  let imports ← many readImport ni
  let exports ← many readExport ne
  return ⟨pages, cap, globals, segments, functions, imports, exports⟩

structure Contents.Fits (c : Contents) : Prop where
  pages : c.pages ≤ c.cap
  cap : c.cap ≤ 65536
  globals : ∀ x ∈ c.globals, x < 256^8
  segments : ∀ s ∈ c.segments, s.1 + s.2.length ≤ c.pages * 65536
  functions : ∀ f ∈ c.functions, f.entry < 256^8
  exports : ∀ e ∈ c.exports, e.Fits

theorem reads {c : Contents} (h : c.Fits) (size : c.bytes.length < 256^8) :
    Parses read c.bytes c := by
  have pm := h.pages
  have limit := h.cap
  have globals := count_bound (encode := q) (by simp [q_length]) c.globals
  have segments := count_bound (encode := putSegment) (by intro x; simp only [putSegment, List.length_append, q_length]; omega) c.segments
  have functions := count_bound (encode := putFunction) (by intro x; simp only [putFunction, List.length_append, q_length]; omega) c.functions
  have imports := count_bound (encode := putImport) (by intro x; simp only [putImport, putBlob, List.length_append, q_length]; omega) c.imports
  have exports := count_bound (encode := putExport) (by intro x; simp only [putExport, List.length_append, q_length]; omega) c.exports
  simp only [Contents.bytes, List.length_append] at size
  simp only [Contents.bytes, Contents.header, longs, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_assoc, read]
  refine Parses.bind (read_word (n := 2) (by decide)) ?_
  refine Parses.bind (read_word (n := c.pages) (by omega)) ?_
  refine Parses.bind (read_word (n := c.cap) (by omega)) ?_
  refine Parses.bind (read_word (n := c.globals.length) (by omega)) ?_
  refine Parses.bind (read_word (n := c.segments.length) (by omega)) ?_
  refine Parses.bind (read_word (n := c.imports.length) (by omega)) ?_
  refine Parses.bind (read_word (n := c.functions.length) (by omega)) ?_
  refine Parses.bind (read_word (n := c.exports.length) (by omega)) ?_
  refine Parses.bind (many_read (encode := q) (fun _ hx _ => read_word hx) h.globals (by omega)) ?_
  have offsets : ∀ s ∈ c.segments, s.1 < 256^8 := by
    intro s hs
    have := h.segments _ hs
    omega
  refine Parses.bind (many_read read_segment offsets (by omega)) ?_
  refine Parses.bind (many_read read_function h.functions (by omega)) ?_
  refine Parses.bind (many_read read_import (xs := c.imports) (fun _ _ => trivial) (by omega)) ?_
  exact Parses.bind_nil (many_read read_export h.exports (by omega)) (.pure' _)

theorem parse {c : Contents} (h : c.Fits) (size : c.bytes.length < 256^8) :
    read.run c.bytes = .ok (c, []) := by
  simpa only [List.append_nil] using reads h size []

#print axioms parse

end LeanExe.X86.Native.Object.Info
