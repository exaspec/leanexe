module

public import DirectX86.FairKernel

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

open X86.Demo Execution

variable {X : Setting} {sys : System} {observe : Log → Prop} {status : Bits 32}
    {x : Machine} {u : UserRegs} {v : View interface State} {r : Regs}
open LeanExe.Wasi

variable {ptr ip flags result : U64} {op : Operation}
    {Q : UserRegs → View interface State → Prop}

theorem ContinuesAt.returned (next : ContinuesAt X sys observe status Q)
    (plain : Plain u) (idle : Ready v.kernel 0)
    (regs : agrees { (x.a.set .rcx ip).set .r11 flags with rip := ip } x.f u)
    (finish : ∀ rcx r11 f, f.df = x.a.flags.df →
      Starts X sys observe status ⟨clobber x.a ip result rcx r11 f,v,x.f⟩) :
    Linux.Resumed Q (Linux.returned u result) v := by
  intro junk
  refine next _ _ {plain with} idle ?_
  change Starts X sys observe status ⟨(intRegs u).set .rax result,v,simd u⟩
  rw [regs.1,regs.2]
  exact finish _ _ _ rfl

theorem read_log {cap : UInt64} (a : Answer (.read cap)) :
    received v 0 ptr cap.toBitVec a.result (raw a.input) =
      serviced v ptr (.read cap) a.result a.input 0 := by
  simp only [received,serviced,noted,transferred,putBytes,exchanges,Operation.transfer,
    readRequest,View.answered,View.asked,View.note,List.append_assoc]
  rfl

theorem write_log {out : Output} {bs : LeanExe.Bytes} (a : Answer (.write out bs)) :
    v.answered 0 (sent out bs) ⟨a.result,[],none⟩ =
      serviced v ptr (.write out bs) a.result a.input 0 := by
  simp only [serviced,noted,transferred,exchanges,Operation.transfer,
    sent,writeRequest,View.answered,View.asked,View.note,List.append_assoc]
  rfl

theorem Starts.transfer (issue : Entered X op ptr ip x)
    (finish : ∀ rcx r11 f, f.df = x.a.flags.df →
      let a := sys.answer x.v.trace op
      Starts X sys observe status ⟨clobber x.a ip a.result rcx r11 f,
        serviced x.v ptr op a.result a.input 0,x.f⟩) :
    Starts X sys observe status x := by
  refine Starts.kernel issue.cycle ?_
  intro Q next r z flags p args plain regs
  have low : ptr.toNat ≤ taskSize := Nat.le_trans (Nat.le_add_right ..) issue.low
  cases op with
  | read cap =>
    obtain ⟨bs,len,access⟩ := issue.buffer
    have dx : Bits.ofNat 64 (Operation.read cap).requested = cap.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      exact Nat.mod_eq_of_lt cap.toNat_lt
    have t : Transfer (syscallContext r z).gpr 0 0 ptr cap.toBitVec :=
      ⟨args.1,by rw [show (syscallContext r z).gpr = z.gpr from rfl,args.2.1]; rfl,
        args.2.2.1,args.2.2.2.trans dx,low⟩
    refine read_wp (u := syscallContext r z) t p (access .write (.inr rfl)) len.symm
      (receive_limit (sys.answer _ _)) read_answer ?_
    rw [read_log]
    exact next.returned plain p regs finish
  | write out bs =>
    let n := Bits.ofNat 64 bs.data.size
    have t : Transfer (syscallContext r z).gpr 1 out.fd.toBitVec ptr n :=
      ⟨args.1,by rw [show (syscallContext r z).gpr = z.gpr from rfl,args.2.1]; cases out <;> rfl,
        args.2.2.1,args.2.2.2,low⟩
    have openFd : x.v.kernel.Has 0 out.fd.toBitVec.toNat := by
      cases out
      · exact p.output
      · exact p.err
    have size : n.toNat = (raw bs.data.data.toList).length := by
      rw [raw_length,Array.length_toList]
      exact Nat.mod_eq_of_lt issue.fit
    refine write_wp (u := syscallContext r z) t p openFd issue.buffer size (write_answer issue.fit) ?_
    erw [write_log (ptr := ptr) (sys.answer _ (.write out bs))]
    exact next.returned plain p regs finish

#print axioms Starts.transfer
end LeanExe.X86.StaticSum.Kernel
