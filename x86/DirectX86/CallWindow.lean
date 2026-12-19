module

public import DirectX86.CallCompose
public import DirectX86.CallStatus

/-! Compose argument setup and the status branch with a returning
native call. The executable interval must survive the callee's writes. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def prepare (a : IntRegs) (slot : Nat) : IntRegs :=
  { a with gpr := (a.gpr.set .rdi (a.gpr.get .r12)).set .rsi (addr (a.gpr.get .rsp) slot) }

structure Window (X : Setting) (a : IntRegs) (v : MachineView) (bytes : List Byte)
    (base off target slot : Nat) (delta : U64) : Prop where
  prefixOK : checkSite (bytes.take 16) off target slot = true
  suffixOK : statusOK (bytes.drop 16) delta = true
  length : bytes.length = 24
  atStart : a.rip = pc (base+off) 0
  fits : base+off+24 < 2^47
  exitLow : (pc (base+off+16) 8 + delta).toNat < 2^47
  code : PointsTo v.kernel.space X.footprint v.mem .execute (base+off) bytes

variable {X : Setting} {a b c d : IntRegs} {v w u : MachineView} {bytes : List Byte}
  {base off target slot pos len size n m steps site : Nat} {exe : Disk}
  {sp frame p q balance low delta : U64} {caller words scratch : Words}

theorem PreparedCall.regs (h : PreparedCall exe pos len size n X a v target m sp frame p q
    balance caller words scratch) (eq : b.gpr = a.gpr) :
    PreparedCall exe pos len size n X b v target m sp frame p q balance caller words scratch :=
  { h with
    rsp := eq ▸ h.rsp
    instanceLow := eq ▸ h.instanceLow
    field := eq ▸ h.field
    pointer := eq ▸ h.pointer }

theorem Window.success {y : UInt64} (h : Window X a v bytes base off target slot delta)
    (regs : b.gpr = (prepare a slot).gpr)
    (ret : Resumed X b v (base+off+11) p q balance low m words y c w)
    (stack : base+off+24 ≤ low.toNat) (budget : base+off+24 ≤ p.toNat)
    (vector : base+off+24 ≤ q.toNat) :
    Reaches X (Returned X a v (pc (base+off) 24) p q balance low m words y) 2 c w := by
  obtain ⟨rip, rsp, r12, r13, keep, zero, kernel, trace, funds, data, preserve⟩ := ret
  have here := preserve h.code (.inl (by rw [h.length]; exact stack))
    (.inl (by rw [h.length]; exact budget)) (.inl (by rw [h.length]; exact vector))
  refine (status h.suffixOK rip h.fits h.exitLow (here.drop 16)).mono ?_
  rintro d _ ⟨rfl, gpr, ip⟩
  rw [zero] at ip
  have original : b.gpr.get .rsp = a.gpr.get .rsp := by simp [regs, prepare, Table.get_set]
  rw [original] at preserve
  refine ⟨ip, ?_, ?_, ?_, ?_, gpr ▸ zero, kernel, trace, funds, data, preserve⟩
  · rw [gpr, rsp, original]
  · simp [gpr, r12, regs, prepare, Table.get_set]
  · simp [gpr, r13, regs, prepare, Table.get_set]
  · intro g prot
    rw [gpr, keep g prot, regs]
    rcases prot with rfl | rfl | rfl | rfl <;> simp [prepare, Table.get_set]

theorem Window.run {P : UInt64 → Prop} (h : Window X a v bytes base off target slot delta)
    (stack : base+off+24 ≤ low.toNat) (budget : base+off+24 ≤ p.toNat)
    (vector : base+off+24 ≤ q.toNat)
    (call : ∀ b, b.gpr = (prepare a slot).gpr →
      DirectCall X b v (base+off+11) (base+target) (displacement off target)
        ((bytes.take 16).drop 11) →
      Reaches X (fun c w => ∃ y, Resumed X b v (base+off+11) p q balance low m words y c w ∧ P y)
        (steps+1) b v) :
    Reaches X (fun d u => ∃ y, Returned X a v (pc (base+off) 24) p q balance low m words y d u ∧ P y)
      (steps+5) a v := by
  have := h.fits
  refine (setup h.prefixOK h.atStart (by omega) (h.code.take 16)).bind (k := steps+3) ?_
  rintro b _ ⟨rfl, regs, op⟩
  rw [show steps+3 = 2+(steps+1) by omega]
  refine (call b regs op).bind ?_
  rintro c w ⟨y, ret, result⟩
  exact (h.success regs ret stack budget vector).mono fun _ _ done => ⟨y, done, result⟩

theorem RejectsLinked.through {charge : Nat} (f : RejectsLinked exe pos len size charge)
    (h : Window X a v bytes base off target slot delta)
    (ready : PreparedCall exe pos len size n X (prepare a slot) v (base+target) m sp frame p q
      balance caller words scratch)
    (short : balance.toNat < charge) (stack : base+off+24 ≤ sp.toNat) :
    Reaches X (fun d u =>
      d.rip = pc (base+off+16) 8 + delta ∧ d.gpr = (prepare a slot).gpr.set .rax 4 ∧
      Outside X sp 3 v u ∧
      Cells X (base+target) (exe.codeSlice pos len) sp 3
        (returnSlot caller (base+off+11)) u) 10 a v := by
  have := h.fits
  refine (setup h.prefixOK h.atStart (by omega) (h.code.take 16)).bind (k := 8) ?_
  rintro b _ ⟨rfl, regs, op⟩
  refine (f.invoke op (ready.regs regs) short).bind (k := 2) ?_
  rintro c w ⟨rip, returned, out, saved⟩
  have here := out.keep h.code (.inl (by rw [h.length]; exact stack))
  refine (status h.suffixOK rip h.fits h.exitLow (here.drop 16)).mono ?_
  rintro d _ ⟨rfl, gpr, ip⟩
  rw [returned, Table.get_set_self] at ip
  rw [regs] at returned
  exact ⟨ip, gpr.trans returned, out, saved⟩

#print axioms Window.success
#print axioms Window.run
#print axioms RejectsLinked.through

end LeanExe.X86.Link
