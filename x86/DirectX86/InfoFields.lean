module

public import DirectX86.InfoWrite

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm

abbrev ExportKey := String × Nat × Nat

def exportKeys (m : Wasm.Module) : List ExportKey :=
  m.exports.map (fun e => (e.name, 0, e.funcIdx)) ++
  m.tableExports.map (fun (name, i) => (name, 1, i)) ++
  m.memoryExports.map (fun (name, i) => (name, 2, i)) ++
  m.globalExports.map (fun (name, i) => (name, 3, i))

def memory (m : Wasm.Module) : MemDecl := m.memory.getD { pagesMin := 0, pagesMax := some 0 }

def Active (pages : Nat) (seg : DataSegment) (s : Segment) :=
  ∃ off, seg.offset = some off ∧ seg.memIdx = 0 ∧ seg.offsetExpr = [] ∧
    s = (off.toNat, seg.bytes) ∧ off.toNat + seg.bytes.length ≤ pages * 65536

def Tags := List.Forall₂ fun t b => tag t = .ok b

def Identifies (m : Wasm.Module) (im : Image) (i : Nat) (f : Function) :=
  im.entries[i]? = some f.entry ∧ ∃ ps rs, Native.signature m i = .ok (ps, rs) ∧
    Tags ps f.params ∧ Tags rs f.results

def importNames (d : ImportDecl) : Import := (d.module.toUTF8.data.toList, d.name.toUTF8.data.toList)

def Names (m : Wasm.Module) (key : ExportKey) (e : Export) :=
  e.name = key.1.toUTF8.data.toList ∧ e.kind = key.2.1 ∧ e.index = key.2.2 ∧
    (if e.kind = 3 then ∃ g ty b, m.globals[e.index]? = some g ∧
      globalType g = .ok ty ∧ tag ty = .ok b ∧ e.type = b.toNat ∧ e.writable = (if g.isMut then 1 else 0)
    else e.type = 0 ∧ e.writable = 0)

structure Describes (m : Wasm.Module) (im : Image) (c : Contents) : Prop where
  pages : c.pages = (memory m).pagesMin.toNat
  cap : c.cap = ((memory m).pagesMax.getD 65536).toNat
  limits : c.pages ≤ c.cap ∧ c.cap ≤ 65536
  globals : List.Forall₂ (fun g x => globalWord g = .ok x) m.globals c.globals
  segments : List.Forall₂ (Active c.pages) (memory m).data c.segments
  functions : List.Forall₂ (Identifies m im) (List.range (m.funcs.length + m.imports.length)) c.functions
  imports : c.imports = m.imports.map importNames
  exports : List.Forall₂ (Names m) (exportKeys m) c.exports

theorem tags {ts : List ValueType} {bs : Bytes} (h : ts.mapM tag = .ok bs) : Tags ts bs := by
  induction ts generalizing bs with
  | nil => cases h; exact .nil
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, head, h⟩ := unbind h
    obtain ⟨rest, tail, h⟩ := unbind h
    cases Except.ok.inj h
    exact .cons head (ih tail)

theorem tags_append {ps rs : List ValueType} {bs : Bytes}
    (h : (ps ++ rs).mapM tag = .ok bs) :
    ∃ p r, bs = p ++ r ∧ Tags ps p ∧ Tags rs r := by
  rw [List.mapM_append] at h
  obtain ⟨p, hp, h⟩ := unbind h
  obtain ⟨r, hr, h⟩ := unbind h
  exact ⟨p, r, (Except.ok.inj h).symm, tags hp, tags hr⟩

theorem data_bytes (off : Nat) (bs : Bytes) :
    (blob (block (q off)) (block bs)).data.toList = putSegment (off, bs) := by
  rw [blob_eq _ _ (by change (q off).length % 8 = 0; rw [q_length])]
  rfl

theorem function_bytes {ps rs : List ValueType} {p r : Bytes}
    (hp : Tags ps p) (hr : Tags rs r) (e : Nat) :
    (pad (block (longs [e,ps.length,rs.length] ++ (p ++ r)))).data.toList =
      putFunction ⟨e,p,r⟩ := by
  rw [pad_eq, hp.length_eq, hr.length_eq]
  have eq (n : Nat) (xs : Bytes) : padding (q n ++ xs) = q n ++ padding xs :=
    padding_eq (by rw [q_length])
  simp [block, longs, putFunction, eq]

theorem import_bytes (im : Wasm.ImportDecl) :
    (blob (blob {} im.module.toUTF8) im.name.toUTF8).data.toList = putImport (importNames im) := by
  rw [blob_eq, blob_eq _ _ (by rfl)]
  · rfl
  · rw [blob, pad_eq]
    apply padded

theorem export_bytes (i k t w : Nat) (name : String) :
    (blob (block (longs [i,k,t,w])) name.toUTF8).data.toList =
      putExport ⟨i,k,t,w,name.toUTF8.data.toList⟩ := by
  rw [blob_eq]
  · simp [block, longs, putExport]
  · change (longs [i,k,t,w]).length % 8 = 0
    simp [longs, q_length]

end LeanExe.X86.Native.Object.Info
