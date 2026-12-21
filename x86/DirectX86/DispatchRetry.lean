module

public import DirectX86.Syscall

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

structure Calling (s : Site) (start : IntRegs) (op : Operation)
    (ptr len : UInt32) (a : IntRegs) : Prop extends Pending s start op.number op.fd ptr len a where
  ip : a.rip = pc base 0xb0
  ax : a.gpr.get .rax = Bits.ofNat 64 op.number

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {ptr len : UInt32} {op : Operation} {r : U64} {simdState : SIMD}

theorem Pending.after {idx : Nat} {fd : UInt32}
    (input : Pending s start idx fd ptr len a) {b : IntRegs}
    (same : Saved a b) (args : b.gpr.get .r8 = a.gpr.get .r8)
    (index : b.gpr.get .r9 = a.gpr.get .r9) (di : b.gpr.get .rdi = a.gpr.get .rdi)
    (si : b.gpr.get .rsi = a.gpr.get .rsi) (dx : b.gpr.get .rdx = a.gpr.get .rdx) :
    Pending s start idx fd ptr len b :=
  ⟨input.toSaved.trans same, args.trans input.args, index.trans input.index, di.trans input.di,
   si.trans input.si, dx.trans input.dx⟩

theorem Calling.issue (call : Calling s start op ptr len a)
    (code : HostCode X v) (size : op.requested = len.toNat)
    (access : BufferOK X v (buffer ptr).toNat op) (f : SIMD) :
    Issue X op (buffer ptr) (pc base 0xb2) ⟨a,v,f⟩ := by
  have small := len.toNat_lt
  have loc := ptr.toNat_lt
  refine ⟨?_, call.ax, call.di, call.si, ?_, ?_, ?_, access⟩
  · exact code.fetch (off := 0xb0) (n := 2) (op := .far .syscall) call.ip (by decide +kernel)
  · rw [size]
    refine call.dx.trans ?_
    apply BitVec.eq_of_toNat_eq
    change (widen len).toNat = len.toNat % 2^64
    rw [widen_addr, Nat.mod_eq_of_lt (by omega)]
  · rw [size, buffer_addr, show layout.heap.toNat = 0x41a5e0 from rfl,taskSize, pageBytes]
    omega
  · rw [size]
    omega

theorem Calling.afterOS (call : Calling s start op ptr len a) {rcx r11 : U64}
    {f : Flags} (df : f.df = a.flags.df) :
    Pending s start op.number op.fd ptr len (clobber a (pc base 0xb2) r rcx r11 f) :=
  call.toPending.after (.of_eq rfl rfl rfl rfl rfl rfl rfl (df.trans call.direction))
    rfl rfl rfl rfl rfl

theorem loadNumber (code : HostCode X v) (rip : a.rip = pc base 0xad)
    (input : Pending s start op.number op.fd ptr len a) :
    Path X (fun b w => w = v ∧ Calling s start op ptr len b) a v := by
  refine code.step (n := 3) rip (fun _ _ _ _ _ =>
    Computes.movReg (g := .rax) (src := .r9) ?_) (by decide +kernel)
  exact .done ⟨rfl, ⟨input.after
    (.of_eq rfl rfl rfl rfl rfl rfl rfl input.direction) rfl rfl rfl rfl rfl,
    rfl, input.index⟩⟩

theorem checkInterrupt (code : HostCode X v) (rip : a.rip = pc base 0xb2)
    (input : Pending s start op.number op.fd ptr len a) (ax : a.gpr.get .rax = r) :
    Path X (fun b w => w = v ∧ Pending s start op.number op.fd ptr len b ∧
      b.gpr.get .rax = r ∧ b.rip = pc base (if r = -4 then 0xad else 0xb8)) a v := by
  refine code.step (n := 4) rip (fun _ _ _ _ _ => GPR.cmp64 .rax (-4) ?_) (by decide +kernel)
  refine choose (ip := 0xb6) (n := 2) code rfl .equal 0xad (r = -4)
    (by decide +kernel) (by decide) ?_ ?_
  · change (compareFlags (a.gpr.get .rax) (-4) a.flags).zf = true ↔ _
    rw [GPR.cmpEq, ax]
  exact .done ⟨rfl, input.after (.of_eq rfl rfl rfl rfl rfl rfl rfl input.direction)
    rfl rfl rfl rfl rfl, ax, rfl⟩

theorem retry (code : HostCode X v) (rip : a.rip = pc base 0xb2)
    (input : Pending s start op.number op.fd ptr len a) (ax : a.gpr.get .rax = -4) :
    Path X (fun b w => w = v ∧ Calling s start op ptr len b) a v := by
  refine (checkInterrupt (op := op) code rip input ax).bind ?_
  rintro b _ ⟨rfl, kept, _, back⟩
  rw [ite_eq_left rfl] at back
  exact loadNumber code back kept

#print axioms Calling.issue
#print axioms retry

end LeanExe.X86.StaticSum
