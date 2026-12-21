module

public import DirectX86.LinuxExit

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

variable {ω : Type} {W : World interface ω} {i : Nat} {goal : TraceSpec interface}
    {f : Footprint} {S : Scope} {v : View interface State} {u : UserRegs}
    {Q : UserRegs → View interface State → Prop}
variable {ptr count fd result : U64} {bytes : List Byte}

def writeRequest (fd count : U64) (bytes : List Byte) :=
  Request.syscall .write [.value fd,.input bytes,.value count] false

theorem write_wp (t : Transfer u.gpr 1 fd ptr count) (p : Ready v.kernel i)
    (found : v.kernel.Has i fd.toNat)
    (buffer : PointsTo v.kernel.space f v.mem .read ptr.toNat bytes)
    (size : count.toNat = bytes.length)
    (reply : Exchange W goal i (writeRequest fd count bytes) (Sent bytes.length) v
      (fun a w => a = ⟨result,[],none⟩ ∧ w = v.answered i (writeRequest fd count bytes) a))
    (post : Resumed Q (returned u result)
      (v.answered i (writeRequest fd count bytes) ⟨result,[],none⟩)) :
    KernelProgWp f S.linux W goal i Q (syscall .any S i u) [] v := by
  refine systemCall_wp t.rax p.unfiltered.1 rfl ?_
  obtain ⟨number,file,rfl,rfl,low⟩ := t
  rw [dispatch,callNumber,number]
  refine toWord_wp (perform_wp (use := .inCounted 2) (size ▸ refuses_held buffer :) ?_)
  erw [file,send_write low (p.inherited _) found, size]
  refine borrow_wp buffer ?_
  rw [List.append_nil,KernelProg.bind_assoc]
  have pinned := (grants_one (S := S) buffer).pin (pins := []) rfl
  refine handOver_wp p.toPlain pinned rfl reply fits_sent ?_
  rintro _ _ _ _ _ ⟨rfl,rfl⟩
  exact finish_wp p.toPlain pinned post

#print axioms write_wp
end LeanExe.X86.StaticSum.Kernel
