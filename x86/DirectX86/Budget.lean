module

public import DirectX86.Dispatch
public import DirectX86.Select

/-! The frame budget decision in the first 17 bytes of every defined
function. An insufficient budget returns status 4 before the first store.
The other path continues at the instruction that charges the budget. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Budget
open LeanExe.X86.Dispatch LeanExe.X86.Runtime

def cmp : Instr :=
  .arithmetic (.cmp .b64 (.mem ⟨.ds, .regs (some .rdi) none, 32, .b64⟩ (.reg (.low .rax))))
def enough : Instr := .branch (.jcc .aboveOrEqual .b64 6)

theorem carry (balance need : U64) (flags : Flags) :
    (compareFlags balance need flags).cf = true ↔ balance.toNat < need.toNat := by
  rw [← borrow_bit]
  change BitVec.msb ((~~~balance &&& need) ||| ((~~~balance ||| need) &&& (balance - need))) = true ↔ _
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, BitVec.msb_xor]
  cases BitVec.msb balance <;> cases BitVec.msb need <;> simp

theorem compareSlot {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    {addr balance : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (addrEq : a.gpr.get .rdi + 32 = addr)
    (aligned : addr.toNat % 8 = 0) (low : addr.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read addr.toNat balance.toBytes)
    (k : Q { a with flags := compareFlags balance (a.gpr.get .rax) a.flags } x.mem) :
    s.Computes cmp a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (a := addr) (r' := r) ?_ ?_)))))
  · refine bind_done rfl ?_
    change (.ret (Bits.zext 64 (Bits.zext 64 (r.gpr.get .rdi + 0#64 + 32#64)), r) : Prog _) = _
    rw [BitVec.add_zero]
    exact congrArg (fun v => Prog.ret (v, r)) addrEq
  · exact loadData plain restarts aligned low o held ⟨rfl, _, rfl, k⟩

theorem ops :
    encodePortably (Encode.baseline .long64 []) cmp = some [0x48,0x39,0x47,32] ∧
    encodePortably (Encode.baseline .long64 []) enough = some [0x73,6] ∧
    encodePortably (Encode.baseline .long64 []) (imm .rax 4) = some [0xb8,4,0,0,0] ∧
    encodePortably (Encode.baseline .long64 []) ret = some [0xc3] := by decide +kernel

def prefixBytes (charge : Nat) : List Byte :=
  ([0xb8] ++ Native.word charge ++
    [0x48,0x39,0x47,32,0x73,6,0xb8,4,0,0,0,0xc3]).map UInt8.toBitVec

def check (charge : Nat) (code : List Byte) : Bool :=
  charge < 2^31 && code == prefixBytes charge &&
    encodePortably (Encode.baseline .long64 []) (imm .rax (Bits.ofNat 32 charge)) ==
      some (code.take 5)

def Outcome (charge : Nat) (balance target : U64) (start : Nat) (before : IntRegs)
    (initial : MachineView) (after : IntRegs) (final : MachineView) : Prop :=
  final = initial ∧
    if balance.toNat < charge then
      after.rip = target ∧ after.gpr = (before.gpr.set .rax 4).set .rsp (before.gpr.get .rsp + 8)
    else
      after.rip = pc start 17 ∧ after.gpr = before.gpr.set .rax (Bits.ofNat 64 charge)

def Guards (charge : Nat) (code : List Byte) : Prop :=
  ∀ (X : Setting) (v : MachineView) (a : IntRegs) (start : Nat) (balance target : U64),
    a.rip = pc start 0 →
    start + 17 < 2 ^ 47 →
    PointsTo v.kernel.space X.footprint v.mem .execute start code →
    (a.gpr.get .rdi).toNat + 40 ≤ 2 ^ 47 →
    (a.gpr.get .rdi).toNat % 8 = 0 →
    PointsTo v.kernel.space X.footprint v.mem .read ((a.gpr.get .rdi).toNat + 32) balance.toBytes →
    (balance.toNat < charge →
      (a.gpr.get .rsp).toNat % 8 = 0 ∧ (a.gpr.get .rsp).toNat < 2 ^ 47 ∧
      PointsTo v.kernel.space X.footprint v.mem .read (a.gpr.get .rsp).toNat target.toBytes ∧
      target.toNat < 2 ^ 47) →
    Reaches X (Outcome charge balance target start a v)
      ((if balance.toNat < charge then 2 else 0) + 3) a v

theorem guards {charge : Nat} {code : List Byte} (ok : check charge code = true) :
    Guards charge code := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨bound, rfl⟩, first⟩ := ok
  intro X v a start balance target rip low code fits aligned held stack
  have length : (prefixBytes charge).length = 17 := rfl
  have room : start + (prefixBytes charge).length < 2 ^ 47 := by omega
  have load : Encoded (prefixBytes charge) 0 5 (imm .rax (Bits.ofNat 32 charge)) :=
    ⟨by omega, by rw [List.drop_zero]; exact first⟩
  obtain ⟨op, jae, mov, pop⟩ := ops
  have compare : Encoded (prefixBytes charge) 5 4 cmp := ⟨by omega, op⟩
  have jump : Encoded (prefixBytes charge) 9 2 enough := ⟨by omega, jae⟩
  have status : Encoded (prefixBytes charge) 11 5 (imm .rax 4) := ⟨by omega, mov⟩
  have done : Encoded (prefixBytes charge) 16 1 ret := ⟨by omega, pop⟩
  let addr := a.gpr.get .rdi + 32#64
  have atSlot : addr.toNat = (a.gpr.get .rdi).toNat + 32 := by
    simp [addr, BitVec.toNat_add]
    change BitVec.toNat (a.gpr.get .rdi) + 40 ≤ 2 ^ 47 at fits
    omega
  have slotEq : (a.gpr.set .rax (Bits.ofNat 64 charge)).get .rdi + 32 = addr := by
    simp [Table.get_set, addr]
  have extend : (Bits.ofNat 32 charge).setWidth 64 = Bits.ofNat 64 charge := by
    apply BitVec.eq_of_toNat_eq
    simp only [Bits.ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show charge < 2^32 by omega)]
  have dest : pc start 11 + 6 = pc start 17 := (BitVec.ofNat_add ..).symm
  have destLow : (pc start 11 + 6).toNat < 2 ^ 47 := by
    rw [dest]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) low
  have cf : (compareFlags balance (Bits.ofNat 64 charge) a.flags).cf = true ↔
      balance.toNat < charge := by
    rw [carry]
    change balance.toNat < charge % (2 ^ 64) ↔ _
    rw [Nat.mod_eq_of_lt (show charge < 2 ^ 64 by omega)]
  rw [← atSlot] at held
  refine Dispatch.next code room load rip fun _ _ _ _ _ => setImm ?_
  rw [extend]
  refine Dispatch.next code room compare rfl fun _ _ _ plain restarts =>
    compareSlot plain restarts slotEq (by omega) (by omega) held ?_
  refine Dispatch.next code room jump rfl fun _ _ _ _ _ => .jcc destLow (fun yes => ?_) fun no => ?_
  · change (!(compareFlags balance ((a.gpr.set .rax _).get .rax) a.flags).cf) = true at yes
    rw [Table.get_set_self] at yes
    have pass : ¬balance.toNat < charge := fun lt => by rw [cf.mpr lt] at yes; contradiction
    rw [ite_eq_right pass, Reaches]
    unfold Outcome
    rw [ite_eq_right pass]
    exact ⟨rfl, dest, rfl⟩
  · change (!(compareFlags balance ((a.gpr.set .rax _).get .rax) a.flags).cf) = false at no
    rw [Table.get_set_self] at no
    have short : balance.toNat < charge := cf.mp (by simpa using no)
    obtain ⟨spAligned, spLow, top, retLow⟩ := stack short
    rw [ite_eq_left short]
    refine Dispatch.next code room status rfl fun _ _ _ _ _ => setImm ?_
    refine Dispatch.next code room done rfl fun _ _ _ plain restarts =>
      nearReturn plain restarts spAligned spLow ?_ top retLow ?_
    · simp [IntRegs.set, Table.get_set]
    · rw [Reaches]
      unfold Outcome
      rw [ite_eq_left short]
      exact ⟨rfl, rfl, by simp [IntRegs.set, Table.set_set]⟩

#print axioms guards

end LeanExe.X86.Budget
