module

public import DirectX86.DetPlusInput
public import DirectX86.Subframe
public import DirectX86.NestedFailure

/-! The complete invocation, including the enclosing frame and the
out-of-line callee's frame. The budget required at entry is 96 + 80. -/

@[expose] public section

open X86 X86.Demo X86.User
namespace LeanExe.X86.DetPlus
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Native
open LeanExe.X86.Copy

def payload : List UInt8 := body.map UInt8.ofBitVec

def answer (args : Words) : UInt64 := 1 + (args 0 * args 3 - args 1 * args 2)

theorem remainder {balance : U64} (paid : 176 ≤ balance.toNat) :
    80 ≤ (balance - Bits.ofNat 64 96).toNat := by
  change 176 ≤ BitVec.toNat balance at paid
  change 80 ≤ BitVec.toNat (balance - 96)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 96 ≤ BitVec.toNat balance; omega)]
  change 80 ≤ BitVec.toNat balance - 96
  omega

set_option maxRecDepth 16000
set_option maxHeartbeats 520000

theorem payload_eq : payload.map UInt8.toBitVec = body := by
  simp [payload, List.map_map, Function.comp_def]

theorem payload_length : payload.length = 133 := by decide +kernel

private theorem bodyCells {X : Setting} {base : Nat} {bp : U64} {ws : Words} {w : MachineView}
    (cells : Cells X (base+343) (window 4 payload) bp 9 ws w) :
    Cells X (base+403) body bp 9 ws w := by
  unfold window at cells
  rw [payload_eq] at cells
  have tail := cells.dropCode
  have lt := tail.before
  rw [List.length_append] at lt
  simp only [List.length_map, argLength] at lt tail
  exact ⟨tail.apart, by omega, tail.aligned, tail.room, tail.text.left, tail.data⟩

theorem word_eq (scratch args : Words) :
    after (loaded (placed scratch args 4)) 4 = answer args := rfl

theorem insufficient {balance : U64} (paid : 96 ≤ balance.toNat) (short : balance.toNat < 176) :
    (balance - Bits.ofNat 64 96).toNat < 80 := by
  change 96 ≤ BitVec.toNat balance at paid
  change BitVec.toNat balance < 176 at short
  change BitVec.toNat (balance - 96) < 80
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact paid)]
  change BitVec.toNat balance - 96 < 80
  omega

theorem body_reject {exe : Disk} {pos : Nat} (reject : RejectsLinked exe pos 305 56 80)
    {X : Setting} {a : IntRegs} {v : MachineView} {base : Nat}
    {sp frame p balance : U64} {saves ws scratch : Words}
    (start : a.rip = pc (base+403) 0) (fits : base+596 < 2^47)
    (context : CallerFrame X a v (base+403) 9 5 4 body ws p frame)
    (ready : PreparedCall exe pos 305 56 7 X (prepare a 5) v base 4 sp frame p
      (addr (a.gpr.get .rsp) 5) balance saves (fromSlot ws 5) scratch)
    (short : balance.toNat < 80) :
    Reaches X (FailedBody X a v (base+575) 9 frame (a.gpr.get .rsp) 4 p balance) 20 a v := by
  refine (prepareInputs ws X (base+403) (a.gpr.get .rsp) a v [] code
    ⟨start, rfl, context.old⟩).bind (k := 10) ?_
  rintro b w ⟨⟨rip, rsp, cells⟩, keep, out⟩
  have prepared := ready.arguments context keep out cells
  have offset : pc (base+485+16) 8 + 66 = pc base 575 := (BitVec.ofNat_add ..).symm
  have atSite : Window X b w setupBytes base 485 0 5 66 := by
    change Cells X (base+403) (inputs.map UInt8.toBitVec ++ code) _ _ _ _ at cells
    refine ⟨checked.1, checked.2, rfl, rip, by omega, ?_, cells.dropCode.text.take 24⟩
    rw [offset]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have top : (a.gpr.get .rsp).toNat = sp.toNat + 24 := by
    have r : a.gpr.get .rsp = sp + 24 := by simpa [prepare, Table.get_set] using ready.rsp
    have room := ready.saves.room
    change BitVec.toNat sp + 8*3 < 2^47 at room
    rw [r]
    simp [BitVec.toNat_add]
    omega
  have stack := ready.stack
  have text := context.text
  rw [← payload_eq, List.length_map, payload_length] at text
  refine (reject.through atSite prepared short (by omega)).mono ?_
  rintro c u ⟨ip, regs, pushed, _⟩
  rw [offset] at ip
  have mem : NestedMemory X frame ((a.gpr.get .rsp).toNat+8*9) p w u := by
    refine ⟨pushed.kernel, pushed.trace, ?_⟩
    intro k loc bytes held range _
    exact pushed.keep held (by omega)
  have sep := ready.fieldStack
  refine ⟨ip, ?_, ?_, ?_, keep.retains.trans ?_, mem.pre out ready.below (by omega),
    pushed.field prepared.funds (by omega)⟩
  · simp [regs, prepare, Table.get_set, rsp]
  · simp [regs, prepare, Table.get_set, keep .r12 (by decide) (by decide)]
  · simp [regs, Table.get_set]
  · rintro g (rfl | rfl | rfl | rfl) <;> simp [regs, prepare, Table.get_set]

#print axioms insufficient
#print axioms body_reject

private theorem prepareLayout {exe : Disk} {pos : Nat}
    (text : exe.codeSlice (pos+343) (window 4 payload).length = window 4 payload)
    {X : Setting} {a : IntRegs} {v : MachineView} {base m : Nat}
    {sp bp low p q balance : U64} {caller args scratch : Words}
    (setup : MappedCall exe (pos+305) 291 72 9 X a v (base+305) m sp bp p q balance
      caller args scratch)
    (before : base+596 ≤ low.toNat) :
    Layout X a v (base+305) 4 9 m 72 sp bp p q balance caller args scratch
      (exe.bytes (pos+305) 17) (exe.bytes (pos+322) 21) payload (exe.bytes (pos+575) 21) ∧
    stop (base+305) 4 payload + 21 ≤ low.toNat := by
  have exitEq : exitAt 4 payload = 270 := by rw [exitAt, exitOffset, payload_length]
  have outer : MappedCall exe (pos+305) (exitAt 4 payload + 21) 72 9 X a v (base+305) m
      sp bp p q balance caller args scratch := by rw [exitEq]; exact setup
  have layout := MappedCall.layout (k := 4) (body := payload) outer text
  rw [exitEq] at layout
  have codeBound : stop (base+305) 4 payload + 21 ≤ low.toNat := by
    rw [stop, exitOffset, payload_length]
    exact before
  exact ⟨layout, codeBound⟩

private theorem beforeBody {exe : Disk} {pos : Nat}
    {X : Setting} {a : IntRegs} {v : MachineView} {base m : Nat}
    {sp bp innerSp low p q balance : U64} {caller args scratch saves temp : Words}
    (setup : MappedCall exe (pos+305) 291 72 9 X a v (base+305) m sp bp p q balance
      caller args scratch)
    (deeper : Subframe exe pos 305 56 7 X v base innerSp low bp p saves temp)
    (before : base+596 ≤ low.toNat)
    {b : IntRegs} {w : MachineView}
    (atBody : At X (base+343) (window 4 payload) bp 9 (placed scratch args 4) 60 b w)
    (inst : b.gpr.get .r12 = a.gpr.get .rdi)
    (funds : Budget.Field X w p (balance - Bits.ofNat 64 96))
    (pre : Outside X bp 9 (FrameContract.activeView v a sp p balance 96) w) :
    CallerFrame X b w (base+403) 9 5 4 body (placed scratch args 4) p low ∧
    PreparedCall exe pos 305 56 7 X (prepare b 5) w base 4 innerSp low p
      (addr (b.gpr.get .rsp) 5) (balance - Bits.ofNat 64 96)
      saves (fromSlot (placed scratch args 4) 5) temp := by
  let ws := placed scratch args 4
  have endCode : base+596 ≤ p.toNat := setup.codeField
  obtain ⟨_, rsp, cells⟩ := atBody
  have active := deeper.active setup.saves.room setup.stack pre
  have vBody := bodyCells (base := base) cells
  have context : CallerFrame X b w (base+403) 9 5 4 body ws p low := by
    refine ⟨rsp.symm ▸ vBody, by decide, by decide, ?_, ?_, ?_⟩
    · rw [← payload_eq, List.length_map, payload_length]; omega
    · rw [← payload_eq, List.length_map, payload_length]; omega
    · rw [rsp]
      have := setup.fieldStack; have := setup.stack; omega
  have ready := active.prepareCall rsp (inst.symm ▸ setup.instanceLow)
    (by rw [inst]; exact setup.field) funds context
  exact ⟨context, ready⟩

theorem invoke {exe : Disk} {pos extra : Nat}
    (callee : RunsLinked exe pos 305 56 80 4 7 46 source 0)
    (frame : FrameContract wrapper extra 72 96 (exe.bytes (pos+305) 17)
      (exe.bytes (pos+322) 21) (exe.bytes (pos+575) 21))
    (text : exe.codeSlice (pos+343) (window 4 payload).length = window 4 payload)
    {X : Setting} {a : IntRegs} {v : MachineView} {base m : Nat}
    {sp bp innerSp low p q balance : U64} {caller args scratch saves temp : Words}
    (setup : MappedCall exe (pos+305) 291 72 9 X a v (base+305) m sp bp p q balance
      caller args scratch)
    (deeper : Subframe exe pos 305 56 7 X v base innerSp low bp p saves temp)
    (before : base+596 ≤ low.toNat)
    (vector : q.toNat + 8*m ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat)
    (policy : Budget.restartSafe X.config) (paid : 176 ≤ balance.toNat) (count : 4 ≤ m) :
    Reaches X (Success X a v (caller 2).toBitVec p q balance low sp m args (answer args))
      91 a v := by
  obtain ⟨layout, codeBound⟩ := prepareLayout text setup before
  have top := deeper.top
  have depth := deeper.stack
  have endCode : base+596 ≤ p.toNat := setup.codeField
  have bound : base+596 < 2^47 := by have := setup.funds.low; omega
  let ws := placed scratch args 4
  have checks : Checks 4 := ⟨by decide +kernel, by decide +kernel⟩
  rw [← word_eq scratch]
  refine invokeNested (steps := 65) (us := after (loaded ws)) (low := low) (start := base+305)
    (k := 4) (m := m) (n := 9) (body := payload) (balance := balance) (args := args)
    (caller := caller) (scratch := scratch) (a := a) (v := v) (sp := sp) (base := bp)
    (p := p) (q := q) frame policy (by omega)
    layout checks count (by omega) (by decide) codeBound (by omega) vector ?_
  intro b w atBody inst funds pre
  obtain ⟨context, ready⟩ := beforeBody setup deeper before atBody inst funds pre
  have rsp := atBody.2.1
  refine (body_run callee atBody.1 bound context ready policy (remainder paid)).mono ?_
  rintro c u ⟨⟨ip, stack, data⟩, r12, r13, saved, mem, field⟩
  rw [rsp] at stack data mem
  unfold NestedResult
  rw [payload_length]
  exact ⟨ip, stack, r12, r13, saved, mem, field, _, _, data⟩

theorem decline {exe : Disk} {pos extra : Nat}
    (reject : RejectsLinked exe pos 305 56 80)
    (frame : FrameContract wrapper extra 72 96 (exe.bytes (pos+305) 17)
      (exe.bytes (pos+322) 21) (exe.bytes (pos+575) 21))
    (text : exe.codeSlice (pos+343) (window 4 payload).length = window 4 payload)
    {X : Setting} {a : IntRegs} {v : MachineView} {base m : Nat}
    {sp bp innerSp low p q balance : U64} {caller args scratch saves temp : Words}
    (setup : MappedCall exe (pos+305) 291 72 9 X a v (base+305) m sp bp p q balance
      caller args scratch)
    (deeper : Subframe exe pos 305 56 7 X v base innerSp low bp p saves temp)
    (before : base+596 ≤ low.toNat)
    (policy : Budget.restartSafe X.config) (paid : 96 ≤ balance.toNat)
    (short : balance.toNat < 176) (count : 4 ≤ m) :
    Reaches X (Failure X a v (caller 2).toBitVec 4 p balance low sp)
      42 a v := by
  obtain ⟨layout, codeBound⟩ := prepareLayout text setup before
  have top := deeper.top
  have depth := deeper.stack
  have endCode : base+596 ≤ p.toNat := setup.codeField
  have bound : base+596 < 2^47 := by have := setup.funds.low; omega
  have checks : Checks 4 := ⟨by decide +kernel, by decide +kernel⟩
  refine invokeFailure (steps := 20) (status := 4) (low := low) (start := base+305)
    (k := 4) (m := m) (n := 9) (body := payload) (balance := balance) (args := args)
    (caller := caller) (scratch := scratch) (a := a) (v := v) (sp := sp) (base := bp)
    (p := p) (q := q) frame policy (by omega)
    layout checks.inputs count (by decide) codeBound (by omega) ?_
  intro b w atBody inst funds pre
  obtain ⟨context, ready⟩ := beforeBody setup deeper before atBody inst funds pre
  have rsp := atBody.2.1
  have rejected := body_reject reject atBody.1 bound context ready (insufficient paid short)
  rw [rsp] at rejected
  rw [stop, exitOffset, payload_length]
  exact rejected

#print axioms decline
#print axioms word_eq
#print axioms payload_eq
#print axioms payload_length
#print axioms remainder
#print axioms invoke

end LeanExe.X86.DetPlus
