module

public import DirectX86.InfoLinked
public import DirectX86.ElfPayloads

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Execution Link

variable {m : Wasm.Module} {src obj : ByteArray} {o e : Disk}

theorem compiled (v : Wasm.Encoding.Spec.Validity.Module m)
    (decoded : Wasm.Encoding.decode src = .ok m) (built : compileObject src = .ok obj)
    (size : obj.size < 2^64) :
    ∃ im info c, Native.compile m = .ok im ∧ describe m im = .ok info ∧
      obj = elf im.code info ∧
      (obj.data.toList.drop 64).take im.code.size = im.code.data.toList ∧
      read.run info.data.toList = .ok (c, []) ∧ Program m im c := by
  obtain ⟨im,info,code,desc,rfl,text,body⟩ := Sim.compiler_correct src obj m v decoded built
  obtain ⟨small,fits⟩ := elf_fits im.code info size
  obtain ⟨c,parsed,names,valid⟩ := read_describe v code desc small fits
  exact ⟨im,info,c,code,desc,rfl,text,parsed,v,compile_scalar code,names,valid,body⟩

theorem executable (v : Wasm.Encoding.Spec.Validity.Module m)
    (decoded : Wasm.Encoding.decode src = .ok m) (built : compileObject src = .ok o.contents)
    (size : o.size < 2^64) (kept : Preserved o e .code ∧ Preserved o e .info) :
    ∃ im pos data c, Native.compile m = .ok im ∧
      locate o e .code = some pos ∧ locate o e .info = some data ∧
      im.code.data.toList = e.bytes pos (o.length 1) ∧
      read.run (e.bytes data (o.length 2)) = .ok (c, []) ∧ Program m im c := by
  have small : o.contents.size < 2^64 := by simpa [Disk.contents,Disk.bytes] using size
  obtain ⟨im,info,c,code,_,file,_,parsed,program⟩ := compiled v decoded built small
  obtain ⟨pos,data,lx,ro,text,raw⟩ := Preserved.payloads size file.symm kept
  rw [raw] at parsed
  exact ⟨im,pos,data,c,code,lx,ro,text,parsed,program⟩

#print axioms compiled
#print axioms executable

end LeanExe.X86.Native.Object.Info
