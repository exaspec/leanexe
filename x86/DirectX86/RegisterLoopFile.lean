import DirectX86.RegisterBaseline
import DirectX86.RegisterLoop
import DirectX86.ObjectProgram
import DirectX86.PackedImage
import LeanExe.Pipeline.FileBytes

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace LeanExe.X86.RegisterBaseline
open LeanExe.X86.Link LeanExe.X86.Native

file_theorems baseline RegisterLoop.compiled "../../build/registers/compiled.wasm"
  from RegisterLoop.compiled.bytes

def obj : Disk :=
  ⟨file_nat% "build/registers/compiled.o", file_size% "build/registers/compiled.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/registers/run", file_size% "build/registers/run"⟩

theorem kept : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel),preserved (by decide +kernel)⟩

run_cmd checkDecoder (Lean.mkIdent `image) (Lean.mkIdent `obj) obj.text (obj.entries.getD #[])

run_cmd
  Packed.checkCompilation (Lean.mkIdent `image) (Lean.mkIdent `obj)
    (Lean.mkIdent `source) source

theorem exact_object : Object.compileObject
    (binary_file% "../../build/registers/compiled.wasm") = .ok obj.contents :=
  ((artifacts baseline_file_decode kept (by decide +kernel)).compile_iff (by decide +kernel)).mpr
    ⟨image_entries,image_entries_eq,image⟩

private theorem checkedCharges :
    Execution.Depth.costs source ⟨obj.text,image_entries⟩ charges = true := by
  rw [Execution.Depth.costs, List.all_eq_true]
  intro i hi
  change i ∈ List.range 3 at hi
  have start : source.imports.length = 0 := rfl
  simp only [Execution.charge,start,Nat.add_zero,Nat.not_lt_zero,ite_false,beq_iff_eq]
  rw [Disk.text_word]
  have bound := List.mem_range.mp hi
  interval_cases i <;> decide +kernel

theorem execution :
    ∃ im pos data c, Native.compile source = .ok im ∧
      locate obj exe .code = some pos ∧ locate obj exe .info = some data ∧
      im.code.data.toList = exe.bytes pos (obj.length 1) ∧
      Object.Info.read.run (exe.bytes data (obj.length 2)) = .ok (c, []) ∧ Computes im c := by
  obtain ⟨im,pos,data,c,code,first,second,text,parsed,p⟩ :=
    Object.Info.executable affine.validity baseline_file_decode exact_object (by decide +kernel) kept
  have cost : Execution.Depth.costs source im charges = true := by
    rw [Except.ok.inj (code.symm.trans image)]
    exact checkedCharges
  exact ⟨im,pos,data,c,code,first,second,text,parsed,computes p cost⟩

def raw := binary_file% "../../build/registers/register.bin"

def address := (exe.symbol "register_loop" 0x12 22).getD 0
def position := (exe.mapped address 22 5).getD 0

theorem registerAt : LeanExe.Elf64.FunctionAt exe 62 "register_loop" address position 22 raw := by
  apply LeanExe.Elf64.functionAt <;> decide +kernel

theorem register :
    exe.header = true ∧ exe.symbol "register_loop" 0x12 22 = some address ∧
    exe.mapped address 22 5 = some position ∧
    (exe.bytes position 22).toByteArray = raw ∧ RegisterLoop.Amd64.Executes raw := by
  exact ⟨registerAt.header, registerAt.symbol, registerAt.mapped, registerAt.bytes,
    RegisterLoop.Amd64.verify (by decide +kernel)⟩

theorem linked : RegisterLoop.Amd64.Executes (exe.bytes position 22).toByteArray :=
  registerAt.transfer register.2.2.2.2

#print axioms registerAt
#print axioms linked
#print axioms register
#print axioms exact_object
#print axioms execution

end LeanExe.X86.RegisterBaseline
