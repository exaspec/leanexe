module

public import DirectX86.DispatchOps
public import DirectX86.Module

/-! Execute import stubs in the Rattle program logic. A successful step
includes instruction fetch, with the actual bytes mapped at the current
RIP. A continuation supplies the behavior outside the stub. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.User.Linux X86.Demo

namespace LeanExe.X86.Dispatch
open LeanExe.X86.Runtime

abbrev MachineView := View interface State

/-- A finite sequence of fetched, non-syscall computations. As in the
Rattle cycle rule, a mapped page fault may restart the instruction. -/
def Reaches (X : Setting) (post : IntRegs → MachineView → Prop) :
    Nat → IntRegs → MachineView → Prop
  | 0, a, v => post a v
  | n+1, a, v =>
    ∃ bytes i next,
      Fetches (fun _ _ _ => true) X.config X.footprint a v bytes i next ∧
      ∀ onFault env saved,
        let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, env⟩
        Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
        s.Computes i { a with rip := next } ⟨saved, v.mem, false⟩ fun b m =>
          Reaches X post n b { v with mem := m }

variable {X : Setting} {post : IntRegs → MachineView → Prop} {n : Nat}
  {a : IntRegs} {v : MachineView}

/-- Compose a finite computation with any verified continuation. -/
theorem Reaches.halts (run : Reaches X post n a v)
    (k : ∀ b w, post b w → Halts X b w) : Halts X a v := by
  induction n generalizing a v with
  | zero => exact k a v run
  | succ n ih =>
    obtain ⟨_, _, _, fetches, computes⟩ := run
    refine Step.halts fun _ _ _ after => .compute fetches fun _ _ _ o _ restarts r ok now =>
      (computes _ _ _ o.user restarts r ok now).mono ?_
    rintro _ _ _ ⟨saved, b, same, later⟩
    exact ⟨saved, b, same, after _ _ (ih later)⟩

def pc (start off : Nat) : U64 := Bits.ofNat 64 (start + off)

def Encoded (code : List Byte) (off len : Nat) (i : Instr) : Prop :=
  off + len ≤ code.length ∧
  encodePortably (Encode.baseline .long64 []) i = some ((code.drop off).take len)

theorem next {start off len : Nat} {code : List Byte} {i : Instr}
    (held : PointsTo v.kernel.space X.footprint v.mem .execute start code)
    (low : start + code.length < 2 ^ 47) (enc : Encoded code off len i)
    (rip : a.rip = pc start off)
    (k : ∀ onFault env saved,
      let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, env⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i { a with rip := pc start (off + len) } ⟨saved, v.mem, false⟩ fun b m =>
        Reaches X post n b { v with mem := m }) :
    Reaches X post (n+1) a v := by
  have decodes cpu : Decodes cpu ((code.drop off).take len) i :=
    fun _ => encodePortablyDecodes _ _ _ _ (Encode.extends_baseline rfl) enc.2
  refine ⟨_, _, _, .inCode held off len rip enc.1 low decodes (fun _ _ _ => rfl), ?_⟩
  rw [Nat.add_assoc]
  exact k

theorem Encoded.after {code : List Byte} {off len : Nat} {i : Instr}
    (size : code.length = 22) (tail : code.drop 5 = Native.callbackBytes.map UInt8.toBitVec)
    (h : Encoded (Native.callbackBytes.map UInt8.toBitVec) off len i) :
    Encoded code (5 + off) len i := by
  rw [← tail] at h
  obtain ⟨inside, op⟩ := h
  rw [List.length_drop] at inside
  rw [List.drop_drop] at op
  exact ⟨by omega, op⟩

theorem encoded {idx : Nat} {code : List Byte} (ok : Native.dispatchOK idx code = true) :
    idx < 2^32 ∧ code.length = 22 ∧
    Encoded code 0 5 (imm .rdx (Bits.ofNat 32 idx)) ∧
    Encoded code 5 4 callback ∧
    Encoded code 9 3 (testSelf .rax) ∧
    Encoded code 12 2 absent ∧
    Encoded code 14 2 tailCall ∧
    Encoded code 16 5 (imm .rax 5) ∧
    Encoded code 21 1 ret := by
  simp only [Native.dispatchOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨bound, len⟩, mov⟩, rest⟩ := ok
  refine ⟨bound, len, ⟨by omega, by rw [List.drop_zero]; exact mov⟩,
    .after (off := 0) len rest ?_, .after (off := 4) len rest ?_,
    .after (off := 7) len rest ?_, .after (off := 9) len rest ?_,
    .after (off := 11) len rest ?_, .after (off := 16) len rest ?_⟩
  all_goals unfold Encoded; decide +kernel

/-- At the callback boundary the caller's stack and arguments are intact.
A null callback instead returns LX_IMPORT to the saved address. In both
cases the kernel state, trace and memory are unchanged. -/
def Result (idx : Nat) (before : IntRegs) (initial : MachineView) (fn target : U64)
    (after : IntRegs) (final : MachineView) : Prop :=
  let args := before.gpr.set .rdx (Bits.ofNat 64 idx)
  final = initial ∧ after.flags.df = before.flags.df ∧
    if fn = 0 then
      after.rip = target ∧
      after.gpr = (args.set .rax 5).set .rsp (before.gpr.get .rsp + 8)
    else after.rip = fn ∧ after.gpr = args.set .rax fn

/-- The return slot is needed only when the dispatch pointer is null. -/
def Handles (idx : Nat) (code : List Byte) : Prop :=
  ∀ (X : Setting) (v : MachineView) (a : IntRegs) (start : Nat) (fn target : U64),
    a.rip = pc start 0 →
    start + 22 < 2 ^ 47 →
    PointsTo v.kernel.space X.footprint v.mem .execute start code →
    (a.gpr.get .rdi).toNat + 48 ≤ 2 ^ 47 →
    (a.gpr.get .rdi).toNat % 8 = 0 →
    PointsTo v.kernel.space X.footprint v.mem .read ((a.gpr.get .rdi).toNat + 40) fn.toBytes →
    fn.toNat < 2 ^ 47 →
    (fn = 0 →
      (a.gpr.get .rsp).toNat % 8 = 0 ∧ (a.gpr.get .rsp).toNat < 2 ^ 47 ∧
      PointsTo v.kernel.space X.footprint v.mem .read (a.gpr.get .rsp).toNat target.toBytes ∧
      target.toNat < 2 ^ 47) →
    Reaches X (Result idx a v fn target) ((if fn = 0 then 2 else 1) + 4) a v

theorem testFlags {s : WpEnv} {a : IntRegs} {x : InstrState}
    {Q : IntRegs → Contents → Prop} {g : Gpr}
    (k : ∀ f : Flags, f.zf = (a.gpr.get g == 0#64) → f.sf = (a.gpr.get g).msb →
      f.df = a.flags.df →
      Q { a with flags := f } x.mem) : s.Computes (User.testSelf g) a x Q := by
  rintro r _ rfl
  rw [← BitVec.and_self (x := Table.get _ g)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_ ?_ ?_⟩ <;> rfl
  · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_ ?_ ?_⟩⟩ <;> rfl

theorem testDF {s : WpEnv} {a : IntRegs} {x : InstrState}
    {Q : IntRegs → Contents → Prop} {g : Gpr}
    (k : ∀ f : Flags, f.zf = (a.gpr.get g == 0#64) → f.df = a.flags.df →
      Q { a with flags := f } x.mem) : s.Computes (User.testSelf g) a x Q :=
  testFlags fun f z _ df => k f z df

theorem handles {idx : Nat} {bytes : List Byte} (ok : Native.dispatchOK idx bytes = true) :
    Handles idx bytes := by
  intro X v a start fn target rip low code fits aligned held valid stack
  obtain ⟨bound, size, index, load, test, jump, call, status, pop⟩ := encoded ok
  have room : start + bytes.length < 2 ^ 47 := by omega
  let addr := a.gpr.get .rdi + 40#64
  have atSlot : addr.toNat = (a.gpr.get .rdi).toNat + 40 := by
    simp [addr, BitVec.toNat_add]
    change BitVec.toNat (a.gpr.get .rdi) + 48 ≤ 2 ^ 47 at fits
    omega
  have slotEq : (a.gpr.set .rdx (Bits.ofNat 64 idx)).get .rdi + 40 = addr := by
    simp [Table.get_set, addr]
  have extend : (Bits.ofNat 32 idx).setWidth 64 = Bits.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [Bits.ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have dest : pc start 14 + 2 = pc start 16 := (BitVec.ofNat_add ..).symm
  have destLow : (pc start 14 + 2).toNat < 2 ^ 47 := by
    rw [dest]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (show start + 16 < 2 ^ 47 by omega)
  rw [← atSlot] at held
  refine next code room index rip fun _ _ _ _ _ => setImm ?_
  rw [extend]
  refine next code room load rfl fun _ _ _ plain restarts =>
    loadCallback plain restarts slotEq (by omega) (by omega) held ?_
  refine next code room test rfl fun _ _ _ _ _ => testDF fun f z df => ?_
  change f.zf = (((a.gpr.set .rdx _).set .rax fn).get .rax == 0#64) at z
  rw [Table.get_set_self] at z
  refine next code room jump rfl fun _ _ _ _ _ => .jcc destLow (fun yes => ?_) fun no => ?_
  · have missing : fn = 0 := beq_iff_eq.1 (z.symm.trans yes)
    obtain ⟨spAligned, spLow, top, retLow⟩ := stack missing
    rw [ite_eq_left missing]
    refine next code room status dest fun _ _ _ _ _ => setImm ?_
    refine next code room pop rfl fun _ _ _ plain restarts =>
      nearReturn plain restarts spAligned spLow ?_ top retLow ?_
    · simp [IntRegs.set, Table.get_set]
    · rw [Reaches]
      unfold Result
      refine ⟨rfl, df, ?_⟩
      rw [ite_eq_left missing]
      exact ⟨rfl, by simp [IntRegs.set, Table.set_set]⟩
  · have present : fn ≠ 0 := by
      intro eq
      have bad := z.symm.trans (show f.zf = false from no)
      simp [eq] at bad
    rw [ite_eq_right present]
    refine next code room call rfl fun _ _ _ _ _ => transfer ?_ ?_
    · simpa [IntRegs.set, Table.get_set] using valid
    · rw [Reaches]
      unfold Result
      refine ⟨rfl, df, ?_⟩
      rw [ite_eq_right present]
      exact ⟨by simp [IntRegs.set, Table.get_set], rfl⟩

#print axioms Reaches.halts
#print axioms handles

end LeanExe.X86.Dispatch
