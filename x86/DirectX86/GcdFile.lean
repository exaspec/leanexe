import DirectX86.GcdModule
import DirectX86.ObjectProgram
import DirectX86.PackedImage
import LeanExe.Pipeline.FileBytes

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace LeanExe.X86.Gcd
open LeanExe.X86.Link LeanExe.X86.Native

file_theorems gcd Library.Numerics.Arithmetic.Gcd.compiled "../../build/x86/gcd/gcd.wasm"
  from Library.Numerics.Arithmetic.Gcd.compiled.bytes

def obj : Disk :=
  ⟨file_nat% "build/x86/gcd/gcd.o", file_size% "build/x86/gcd/gcd.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/gcd/gcd", file_size% "build/x86/gcd/gcd"⟩

theorem kept : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel),preserved (by decide +kernel)⟩

run_cmd checkDecoder (Lean.mkIdent `image) (Lean.mkIdent `obj) obj.text (obj.entries.getD #[])

run_cmd
  Packed.checkCompilation (Lean.mkIdent `image) (Lean.mkIdent `obj)
    (Lean.mkIdent `source) source

theorem exact_object : Object.compileObject
    (binary_file% "../../build/x86/gcd/gcd.wasm") = .ok obj.contents :=
  ((artifacts gcd_file_decode kept (by decide +kernel)).compile_iff (by decide +kernel)).mpr
    ⟨image_entries,image_entries_eq,image⟩

theorem execution :
    ∃ im pos data c, Native.compile source = .ok im ∧
      locate obj exe .code = some pos ∧ locate obj exe .info = some data ∧
      im.code.data.toList = exe.bytes pos (obj.length 1) ∧
      Object.Info.read.run (exe.bytes data (obj.length 2)) = .ok (c, []) ∧ Computes im c := by
  obtain ⟨im,pos,data,c,code,first,second,text,parsed,p⟩ :=
    Object.Info.executable euclid.validity gcd_file_decode exact_object (by decide +kernel) kept
  have cost : Execution.Depth.costs source im charges = true := by
    cases Except.ok.inj (code.symm.trans image)
    simp only [Execution.Depth.costs, Execution.charge, Disk.text_word]
    decide +kernel
  exact ⟨im,pos,data,c,code,first,second,text,parsed,computes p cost⟩

#print axioms exact_object
#print axioms execution

end LeanExe.X86.Gcd
