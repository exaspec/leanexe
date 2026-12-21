module

public import DirectX86.LinuxExit

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

variable {ω : Type} {W : World interface ω} {i : Nat} {goal : TraceSpec interface}
    {f : Footprint} {S : Scope} {v : View interface State} {u : UserRegs}
    {Q : UserRegs → View interface State → Prop}

abbrev readRow : Signature :=
  ⟨.read,.wide,[Signature.fd .readable,.outReceived 2,.long],.always,[],.reads⟩

def receiver (ptr : U64) (n : Nat) : Marshalled :=
  ⟨.output n, some (outAtLeast [⟨ptr,n,.write⟩] (min · n)), some n⟩

def readArgs (ptr count : U64) : List Marshalled :=
  [lentWord 0, receiver ptr count.toNat, lentWord count]

theorem Ready.table {s : State} {ptr count : U64} {args ask} (p : Ready s i) :
    readRow.onTable i s [0,ptr,count] args ask =
    readingSignals i 0 s (s.recordRoom args) ask := by
  have inh := p.inherited 0
  have live := p.input
  simp [Signature.onTable, FdUse.around, Signature.onFiles, keepingPromises, readRow,
    Signature.fdPromises, Signature.transferPromises, Signature.fd, Param.fdRefusal,
    State.notFound, FdNeed.refusal, FdInfo.lacks, Param.goodFd, State.goodFd, Signature.success,
    FdUse.closesOne, argNat, inh.1, inh.2, beq_eq_false_iff_ne.1 live,
    FdUse.placing, fileUses, FileUse.reads, FileUse.moving, FileUse.onBody, FileUse.atStart, Answered.number,
    Answered.word]

theorem Ready.no_freed_pages {s : State} (p : Ready s i) (r : Buffer) :
    s.freedUnder r = [] := by
  simp [MmState.freedUnder,p.fresh]

theorem Ready.send {s : State} {ptr count : U64} (p : Ready s i) (low : ptr.toNat ≤ taskSize) :
    (readRow.invoke i s [0,ptr,count] (fun _ => true)
      (marshalArg [0,ptr,count])).bind (syscallReturn i u) =
    .ask (.pinLoose ⟨ptr,count.toNat,.write⟩) fun _ =>
      .ask (.unpin (·.kind == .write)) fun _ =>
      ((readingSignals i 0 s (s.recordRoom (readArgs ptr count))
        (drainThenSend i readRow anyResult (readArgs ptr count))).bind
        fun a => (forM (raiseOnSelf i none) (a.signal.filter (readRow.mayRaise [])).toList).bind
          fun _ => .ret a.result).bind (syscallReturn i u) := by
  have args : Linux.mapM (marshalArg [0,ptr,count]) (readRow.params.zip [0,ptr,count]) =
      .ret (readArgs ptr count) := by rfl
  have outs : outputs (readArgs ptr count) = [⟨ptr,count.toNat,.write⟩] := by rfl
  rw [Signature.invoke,args]
  have pin : pinOutputs (readArgs ptr count) =
      .ask (.pinLoose ⟨ptr,count.toNat,.write⟩) fun _ => .ret () := by
    simp only [pinOutputs,outs,Linux.forM,pinData,demandUserStart, (leb_iff ..).2 low]
    rfl
  simp only [Bind.bind, KernelProg.bind,p.table, fillingFreed, pin, outs,
    List.flatMap_cons,List.flatMap_nil,p.no_freed_pages]
  rfl

#print axioms Ready.send

end LeanExe.X86.StaticSum.Kernel
