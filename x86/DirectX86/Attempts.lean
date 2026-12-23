module

public import DirectX86.DispatchRetry

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView} {f : SIMD}
    {ptr len : UInt32} {op : Operation} {r : U64} {input : List UInt8} {n : Nat}
    {sys : System} {post : Machine → Prop}

theorem BufferOK.noted (h : BufferOK X v (buffer ptr).toNat op) (log : Log) :
    BufferOK X (noted v log) (buffer ptr).toNat op := by
  cases op with
  | read cap =>
    obtain ⟨bs, size, ok⟩ := h
    exact ⟨bs, size, ok⟩
  | write => exact h

theorem serviced_again (n : Nat) :
    serviced (noted v op.interrupted) (buffer ptr) op r input n =
    serviced v (buffer ptr) op r input (n+1) := by
  cases op <;> simp [serviced, noted, transferred, putBytes, exchanges, List.append_assoc]

structure Received (s : Site) (start : IntRegs) (op : Operation) (ptr len : UInt32)
    (v : MachineView) (f : SIMD) (r : U64) (y : Machine) : Prop where
  regs : Pending s start op.number op.fd ptr len y.a
  ip : y.a.rip = pc base 0xb2
  ax : y.a.gpr.get .rax = r
  mem : y.v = v
  fp : y.f = f

theorem attempts (code : HostCode X v) (call : Calling s start op ptr len a)
    (size : op.requested = len.toNat) (access : BufferOK X v (buffer ptr).toNat op)
    (f : SIMD) (r : U64) (input : List UInt8) (n : Nat) :
    Attempts X op (buffer ptr) r input
      (Received s start op ptr len (serviced v (buffer ptr) op r input n) f r)
      n ⟨a,v,f⟩ := by
  induction n generalizing a v with
  | zero =>
    exact .final (call.issue code size access f) fun _ _ _ df =>
      ⟨call.afterOS df, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have kept : HostCode X (noted v op.interrupted) := ⟨code.held, code.low⟩
    refine .again (midway := fun y => (y.v = noted v op.interrupted ∧
        Calling s start op ptr len y.a) ∧ y.f = f)
      (call.issue code size access f) ?_ ?_
    · intro rcx r11 flags df
      exact of_path (retry (op := op) kept rfl
        (call.afterOS (r := -4) (rcx := rcx) (r11 := r11) df) rfl) f
    · rintro ⟨b,w,g⟩ ⟨⟨eq, again⟩, fp⟩
      change w = noted v op.interrupted at eq
      change g = f at fp
      subst w g
      rw [← serviced_again]
      exact ih kept again (access.noted _)

def serviceView (v : MachineView) (ptr : UInt32) (ans : Answer op) :=
  serviced v (buffer ptr) op ans.result ans.input ans.retries

theorem issue (code : HostCode X v) (rip : a.rip = pc base 0xad)
    (ready : Pending s start op.number op.fd ptr len a) (size : op.requested = len.toNat)
    (access : BufferOK X v (buffer ptr).toNat op)
    (k : ∀ y, Received s start op ptr len (serviceView v ptr (sys.answer v.trace op)) f
      (sys.answer v.trace op).result y → Process X sys post y) :
    Process X sys post ⟨a,v,f⟩ := by
  refine Process.ofPath (loadNumber (op := op) code rip ready) ?_
  rintro b _ ⟨rfl, call⟩
  exact .io (op := op) (p := buffer ptr) (attempts code call size access f _ _ _) k

theorem Received.returnPath {ans : Answer op} {x : Machine}
    (resp : Received s start op ptr len v f ans.result x)
    (code : HostCode X v) (dst : Destination X s v)
    (ret : Resume X s start (resultView s v (countOf ans.result) (errorOf ans.result))) :
    Path X (Resumed s start 0 (resultView s v (countOf ans.result) (errorOf ans.result)))
      x.a x.v := by
  rw [resp.mem]
  refine (checkInterrupt (op := op) code resp.ip resp.regs resp.ax).bind ?_
  rintro b _ ⟨rfl, regs, ax, done⟩
  rw [ite_eq_right ans.terminal] at done
  refine (classify code done regs.toSaved regs.args ax).bind ?_
  rintro c _ ⟨rfl, cls⟩
  exact completeIO code cls.ip cls.toSaved cls.args cls.ax cls.dx dst ret

#print axioms issue
#print axioms Received.returnPath

end LeanExe.X86.StaticSum
