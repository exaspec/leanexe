module

public import DirectX86.Module
public import Std.Data.TreeSet

@[expose] public section

/-! ELF64 relocatable objects. All calls within .text are PC-relative.
The read-only instance description contains offsets, never host pointers. -/

open Wasm

namespace LeanExe.X86.Native.Object

def q (n : Nat) := le 8 n
def shorts (ns : List Nat) := ns.flatMap (le 2)
def words (ns : List Nat) := ns.flatMap word
def longs (ns : List Nat) := ns.flatMap q

def append (b : ByteArray) (xs : List UInt8) := xs.foldl ByteArray.push b

def pad (b : ByteArray) (alignment : Nat := 8) : ByteArray :=
  append b (List.replicate ((alignment - b.size % alignment) % alignment) 0)

def blob (out : ByteArray) (b : ByteArray) := pad (append out (q b.size) ++ b)

def tag : ValueType → Except String UInt8
  | .i32 => pure 0x7f
  | .i64 => pure 0x7e
  | .f32 => pure 0x7d
  | .f64 => pure 0x7c
  | _ => throw "non-scalar signature"

def globalWord (g : GlobalDecl) : Except String Nat := do
  let _ ← globalType g
  match g.init with
  | .i32 v | .f32 v => return v.toNat
  | .i64 v | .f64 v => return v.toNat
  | _ => throw "non-numeric global"

/-- Construct the specification without intermediate array prefixes.
List.toByteArray is the native implementation of the same operation. -/
def block (xs : List UInt8) : ByteArray := ⟨⟨xs⟩⟩

@[csimp] theorem block_eq_toByteArray : block = List.toByteArray := by
  funext xs
  apply ByteArray.ext
  apply Array.toList_inj.mp
  exact (List.toList_data_toByteArray (l := xs)).symm

/-- Concatenate records without quadratic chains of Array.push in kernel
reduction. Compiled code uses the proved array implementation below. -/
def pack (parts : List ByteArray) : ByteArray :=
  ⟨⟨parts.flatMap (fun p => p.data.toList)⟩⟩

def fastPack (parts : List ByteArray) : ByteArray :=
  parts.foldl (· ++ ·) {}

theorem pack_contents (parts : List ByteArray) :
    (pack parts).data.toList = parts.flatMap (fun p => p.data.toList) := rfl

@[csimp] theorem pack_eq_fastPack : pack = fastPack := by
  have fold (parts : List ByteArray) (init : ByteArray) :
      (parts.foldl (· ++ ·) init).data.toList =
        init.data.toList ++ parts.flatMap (fun p => p.data.toList) := by
    induction parts generalizing init with
    | nil => simp
    | cons p ps ih => simp only [List.foldl_cons, ih, ByteArray.toList_data_append,
        List.flatMap_cons, List.append_assoc]
  funext parts
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [pack_contents, fastPack, fold]
  rfl

def describe (m : Module) (image : Image) : Except String ByteArray := do
  if m.startFunc.isSome || !m.extraMemories.isEmpty || !m.elements.isEmpty then
    throw "module outside the LeanExe scalar encoding profile"
  let mem := m.memory.getD { pagesMin := 0, pagesMax := some 0 }
  let pages := mem.pagesMin.toNat
  let cap := (mem.pagesMax.getD 65536).toNat
  if mem.is64 || cap > 65536 || pages > cap then throw "invalid memory limits"
  let count := m.funcs.length + m.imports.length
  let exports := m.exports.map (fun e => (e.name, 0, e.funcIdx)) ++
    m.tableExports.map (fun (name, i) => (name, 1, i)) ++
    m.memoryExports.map (fun (name, i) => (name, 2, i)) ++
    m.globalExports.map (fun (name, i) => (name, 3, i))
  let mut parts := [block (longs [2, pages, cap, m.globals.length, mem.data.length, m.imports.length,
    count, exports.length])]
  for g in m.globals do
    parts := block (q (← globalWord g)) :: parts
  for seg in mem.data do
    let some off := seg.offset | throw "passive data"
    unless seg.memIdx == 0 && seg.offsetExpr.isEmpty && off.toNat + seg.bytes.length ≤ pages * 65536 do
      throw "active data outside initial memory"
    parts := blob (block (q off.toNat)) (block seg.bytes) :: parts
  for i in [:count] do
    let (ps, rs) ← signature m i
    let some entry := image.entries[i]? | throw s!"missing function {i}"
    let record := longs [entry, ps.length, rs.length] ++ (← (ps ++ rs).mapM tag)
    parts := pad (block record) :: parts
  for im in m.imports do
    parts := blob (blob {} im.module.toUTF8) im.name.toUTF8 :: parts
  -- Ordered comparison reduces in the kernel when checking a file.
  -- String.hash is opaque.
  let mut names : Std.TreeSet String := {}
  for (name, kind, i) in exports do
    let limit := match kind with
      | 0 => count
      | 1 => m.tables.length
      | 2 => if m.memory.isSome then 1 else 0
      | _ => m.globals.length
    unless i < limit do throw s!"bad export {name}"
    if names.contains name then throw s!"duplicate export {name}"
    names := names.insert name
    let mut ty := 0
    let mut writable := 0
    if kind == 3 then
      let some g := m.globals[i]? | throw s!"missing global {name}"
      ty := (← tag (← globalType g)).toNat
      writable := if g.isMut then 1 else 0
    parts := blob (block (longs [i,kind,ty,writable])) name.toUTF8 :: parts
  return pack parts.reverse

def shdr (name kind flags offset len align : Nat) (link info entry : Nat := 0) : List UInt8 :=
  words [name,kind] ++ longs [flags,0,offset,len] ++ words [link,info] ++ longs [align,entry]

def symbol (name : Nat) (kind : UInt8) (index len : Nat) : List UInt8 :=
  word name ++ [kind,0] ++ shorts [index] ++ longs [0,len]

def strings (names : List String) : ByteArray :=
  block (0 :: names.flatMap fun name => name.toUTF8.data.toList ++ [0])

/-- Everything except the text. Its size suffices to construct the header,
alignment, metadata, string and symbol tables, and section headers. -/
def envelope (size : Nat) (info : ByteArray) : ByteArray × ByteArray := Id.run do
  let sym := block (List.replicate 24 0 ++ symbol 1 0x12 1 size ++
    symbol 9 0x11 2 info.size)
  let names := strings ["lx_code", "lx_info"]
  let sections := strings [".text",".rodata",".symtab",".strtab",".shstrtab",".note.GNU-stack"]
  let gap := List.replicate ((8 - size % 8) % 8) (0 : UInt8)
  let rodata := 64 + size + gap.length
  let symbols := rodata + info.size
  let str := symbols + sym.size
  let shstr := str + names.size
  let bytes := pad (pack [info, sym, names, sections])
  let header := [0x7f,0x45,0x4c,0x46,2,1,1] ++ List.replicate 9 0 ++
    shorts [1,62] ++ word 1 ++ longs [0,0,rodata+bytes.size] ++ word 0 ++ shorts [64,0,0,64,7,5]
  let table := List.replicate 64 0 ++
    shdr 1 1 6 64 size 16 ++ shdr 7 1 2 rodata info.size 8 ++
    shdr 15 2 0 symbols sym.size 8 4 1 24 ++ shdr 23 3 0 str names.size 1 ++
    shdr 31 3 0 shstr sections.size 1 ++ shdr 41 1 0 64 0 1
  return (header.toByteArray, pack [gap.toByteArray, bytes, block table])

def elf (code info : ByteArray) : ByteArray :=
  let (head, tail) := envelope code.size info
  head ++ code ++ tail

def compileObject (bytes : ByteArray) : Except String ByteArray := do
  let (m, image) ← fromWasm bytes
  return elf image.code (← describe m image)

end LeanExe.X86.Native.Object
