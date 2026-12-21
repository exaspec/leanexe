module

public import DirectX86.ElfLoad
public import X86Demo.ProofInfra.Proofs.Start

@[expose] public section

namespace LeanExe.X86.Link
open _root_.X86 _root_.X86.User _root_.X86.User.Linux _root_.X86.Demo Execution Dispatch

set_option maxRecDepth 12000

def Disk.asFile (e : Disk) : File :=
  ⟨e.size,fun i => (FileNat.byteAt e.number i).toBitVec⟩

def Disk.segment (e : Disk) (j : Nat) : Elf.Segment :=
  let p := e.program j
  let flags := e.read (p+4) 4
  ⟨e.read (p+16) 8,e.read (p+40) 8,e.read (p+8) 8,e.read (p+32) 8,
    true,flags == 6,flags == 5⟩

def Disk.inImage (e : Disk) (image : Elf) : Bool :=
  image.kind == .exec && image.interpreter.isNone && image.entry == e.read 24 8 &&
  (List.range (e.read 56 2)).all fun j =>
    e.read (e.program j) 4 != 1 || decide (e.segment j ∈ image.segments)

def Disk.accepted (e : Disk) : Bool :=
  (Elf.parse e.asFile).any e.inImage

variable {e : Disk} {image : Elf} {g : Elf.Segment} {addr len flags off : Nat}

theorem Disk.contains_segment (ok : e.inImage image = true) {j}
    (bound : j ∈ List.range (e.read 56 2))
    (load : e.read (e.program j) 4 = 1) : e.segment j ∈ image.segments := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 j bound
  simpa [load] using h

theorem Disk.mapped_segment (ok : e.inImage image = true)
    (found : e.mapped addr len flags = some off) :
    ∃ g ∈ image.segments, g.readable = true ∧ g.writable = (flags == 6) ∧
      g.executable = (flags == 5) ∧ g.addr ≤ addr ∧ addr + len ≤ g.addr + g.fileSize ∧
      g.fileSize ≤ g.memSize ∧ g.offset + g.fileSize ≤ e.size ∧
      off = g.offset + (addr - g.addr) := by
  unfold mapped at found
  simp only [bind,Option.bind,pure] at found
  split at found
  · contradiction
  split at found
  · contradiction
  next j hit =>
    have info := List.find?_some hit
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at info
    obtain ⟨⟨⟨⟨⟨load,kind⟩,low⟩,high⟩,fits⟩,within⟩ := info
    subst flags
    exact ⟨_,contains_segment ok (List.mem_of_find?_eq_some hit) load,
      rfl,rfl,rfl,low,high,within,fits,(Option.some.inj found).symm⟩

theorem Disk.clear_segment (ok : e.inImage image = true)
    (found : e.zeroFill addr len = true) :
    ∃ g ∈ image.segments, g.readable = true ∧ g.writable = true ∧
      g.addr + g.fileSize ≤ addr ∧ addr + len ≤ g.addr + g.memSize := by
  obtain ⟨j,lt,info⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp found).2
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at info
  obtain ⟨⟨⟨⟨load,kind⟩,_⟩,low⟩,high⟩ := info
  exact ⟨_,contains_segment ok lt load,rfl,beq_iff_eq.mpr kind,low,high⟩

#print axioms Disk.mapped_segment
#print axioms Disk.clear_segment

end LeanExe.X86.Link
