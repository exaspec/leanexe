module

public import TestSupport.RegisterLoop.Source
public import DirectX86.GeneralOps
public import DirectX86.NearReturn

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo

namespace RegisterLoop.Amd64
open LeanExe.X86 LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Runtime

def bytes : ByteArray := ⟨#[0x48,0x89,0xf8, 0x48,0x85,0xf6, 0x74,13,
  0x48,0x0f,0xaf,0xc2, 0x48,0x01,0xc8, 0x48,0x83,0xee,1, 0x75,0xf3, 0xc3]⟩

def code : List Byte := bytes.data.toList.map UInt8.toBitVec

def multiply (dst src : Gpr) : Instr :=
  .arithmetic (.imul .b64 (.inPlace dst) (.reg (.low src)) .set)

theorem encoded :
    matchesOp code 0 3 (User.movReg .rax .rdi) ∧
    matchesOp code 3 3 (User.testSelf .rsi) ∧
    matchesOp code 6 2 (.branch (.jcc .equal .b64 13)) ∧
    matchesOp code 8 4 (multiply .rax .rdx) ∧
    matchesOp code 12 3 (User.alu .add .b64 .rax .rcx) ∧
    matchesOp code 15 4 (GPR.aluImm .sub .rsi 1) ∧
    matchesOp code 19 2 (.branch (.jcc .notEqual .b64 (-13))) ∧
    matchesOp code 21 1 ret := by decide +kernel

private theorem keepDF {s : WpEnv} {x : InstrState} {r : Regs} {u n operands Q}
    (k : ∀ f : Flags, f.df = r.flags.df → Q () { r with flags := f } x) :
    s.Runs (Sem.undefine u (n := n) operands [.pf, .af, .zf, .sf]) r x Q := by
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine k _ ?_
    rfl
  · refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => k _ ?_⟩⟩⟩⟩
    rfl

theorem product (dst src : Gpr) :
    Native.SetsKeepingDF (multiply dst src) dst fun t => t.get dst * t.get src := by
  rintro _ _ _ _ k r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.bind (.done rfl
    (keepDF fun _ df => ?_))))))))
  simp only [← low_product] at k
  exact ⟨rfl, _, rfl, k _ df⟩

theorem decrement {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (k : ∀ f : Flags, f.zf = (a.gpr.get .rsi - 1#64 == 0#64) → f.df = a.flags.df →
      Q { a.set .rsi (a.gpr.get .rsi - 1#64) with flags := f } x.mem) :
    s.Computes (GPR.aluImm .sub .rsi 1) a x Q := by
  rintro r _ rfl
  refine ⟨rfl, _, rfl, k _ ?_ ?_⟩ <;> rfl

#print axioms encoded
#print axioms product
#print axioms decrement

variable {X : Setting} {v : MachineView} {base k : Nat} {a b : IntRegs}
  {post : IntRegs → MachineView → Prop}

structure Loaded (X : Setting) (v : MachineView) (base : Nat) : Prop where
  text : PointsTo v.kernel.space X.footprint v.mem .execute base code
  low : base + code.length < 2^47

theorem Loaded.address (h : Loaded X v base) (off : Nat) (small : off ≤ 22) :
    (pc base off).toNat < 2^47 := by
  have room : base + 22 < 2^47 := h.low
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

def head (base n : Nat) := pc base (if n = 0 then 21 else 8)

def word (a : IntRegs) (g : Gpr) := UInt64.ofBitVec (a.gpr.get g)

def update (a : IntRegs) := Library.Random.Lcg.affine (word a .rdx) (word a .rcx)

def regs (a : IntRegs) (x : UInt64) (n : Nat) :=
  (a.gpr.set .rax x.toBitVec).set .rsi (BitVec.ofNat 64 n)

structure At (a : IntRegs) (base : Nat) (x : UInt64) (n : Nat) (b : IntRegs) : Prop where
  rip : b.rip = head base n
  values : b.gpr = regs a x n
  df : b.flags.df = a.flags.df

private theorem branch (base : Nat) :
    pc base 21 + (-13#64) = pc base 8 ∧ pc base 8 + 13#64 = pc base 21 := by
  have eq : pc base 8 + 13#64 = pc base 21 := by
    unfold pc Bits.ofNat
    exact (BitVec.ofNat_add (base+8) 13).symm
  exact ⟨by rw [← eq, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel], eq⟩

private theorem nextRegs {x : UInt64} {n : Nat} (h : At a base x (n+1) b) :
    (((b.gpr.set .rax (b.gpr.get .rax * b.gpr.get .rdx)).set .rax
      (b.gpr.get .rax * b.gpr.get .rdx + b.gpr.get .rcx)).set .rsi (b.gpr.get .rsi - 1#64)) =
        regs a (update a x) n := by
  apply Table.ext
  intro g
  have dec : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  cases g <;> simp [h.values,regs,Table.get_set,update,word,Library.Random.Lcg.affine,
    BitVec.mul_comm,dec]

theorem tick {x : UInt64} {n : Nat} (codeAt : Loaded X v base)
    (h : At a base x (n+1) b) (small : n+1 < 2^64)
    (next : ∀ t, At a base (update a x) n t → Reaches X post k t v) :
    Reaches X post (k+4) b v := by
  obtain ⟨_,_,_,mul,add,sub,jnz,_⟩ := encoded
  have taken := branch base |>.1
  have low : (pc base 21 + (-13#64)).toNat < 2^47 := by
    rw [taken]
    exact codeAt.address _ (by decide)
  refine Slot.step codeAt.text codeAt.low mul (by simpa [head] using h.rip)
    fun _ _ _ _ _ => product .rax .rdx _ _ _ _ fun _ d1 => ?_
  refine Slot.step codeAt.text codeAt.low add rfl
    fun _ _ _ _ _ => GPR.add64 .rax .rcx _ _ _ _ fun _ d2 => ?_
  refine Slot.step codeAt.text codeAt.low sub rfl fun _ _ _ _ _ => decrement fun f zf d3 => ?_
  have zero : f.zf = true ↔ n = 0 := by
    change f.zf = (b.gpr.get .rsi - 1#64 == 0#64) at zf
    rw [zf, beq_iff_eq, h.values, regs, Table.get_set_self, BitVec.ofNat_add,
      show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  have keep : f.df = a.flags.df := d3.trans (d2.trans (d1.trans h.df))
  refine Slot.step codeAt.text codeAt.low jnz rfl fun _ _ _ _ _ =>
    .jcc low (fun yes => next _ ⟨?_,nextRegs (b := b) h,keep⟩) (fun no => next _ ⟨?_,nextRegs (b := b) h,keep⟩)
  · change (!f.zf) = true at yes
    have ne : n ≠ 0 := fun e => by simp [zero.mpr e] at yes
    exact (show pc base 21 + (-13#64) = head base n by rw [head,ite_eq_right ne,taken])
  · change (!f.zf) = false at no
    rw [Bool.not_eq_false'] at no
    have eq := zero.mp no
    rw [head,ite_eq_left eq]

#print axioms tick

theorem start (codeAt : Loaded X v base) (rip : a.rip = pc base 0)
    (next : ∀ t, At a base (word a .rdi) (word a .rsi).toNat t → Reaches X post k t v) :
    Reaches X post (k+3) a v := by
  obtain ⟨mov,test,jz,_⟩ := encoded
  have jump := (branch base).2
  have low : (pc base 8 + 13#64).toNat < 2^47 := by
    rw [jump]
    exact codeAt.address _ (by decide)
  have init : a.gpr.set .rax (a.gpr.get .rdi) = regs a (word a .rdi) (word a .rsi).toNat := by
    apply Table.ext
    intro g
    cases g <;> simp [regs,word,Table.get_set]
  refine Slot.step codeAt.text codeAt.low mov rip fun _ _ _ _ _ => .movReg ?_
  refine Slot.step codeAt.text codeAt.low test rfl fun _ _ _ _ _ => testDF fun f zf df => ?_
  have zero : f.zf = true ↔ (word a .rsi).toNat = 0 := by
    change f.zf = (a.gpr.get .rsi == 0#64) at zf
    rw [zf, beq_iff_eq, ← BitVec.toNat_inj]
    rfl
  refine Slot.step codeAt.text codeAt.low jz rfl fun _ _ _ _ _ =>
    .jcc low (fun yes => next _ ⟨?_,init,df⟩) (fun no => next _ ⟨?_,init,df⟩)
  · rw [head, ite_eq_left (zero.mp yes)]
    exact jump
  · change f.zf = false at no
    have ne : (word a .rsi).toNat ≠ 0 := fun e => by simp [zero.mpr e] at no
    rw [head, ite_eq_right ne]

def returned (v : MachineView) (a : IntRegs) (target : U64) (value : UInt64)
    (b : IntRegs) (w : MachineView) :=
  w = v ∧ b.rip = target ∧ b.flags.df = a.flags.df ∧
    b.gpr = (regs a value 0).set .rsp (a.gpr.get .rsp + 8#64)

theorem iterations {target : U64} (codeAt : Loaded X v base)
    (align : (a.gpr.get .rsp).toNat % 8 = 0) (low : (a.gpr.get .rsp).toNat < 2^47)
    (stack : PointsTo v.kernel.space X.footprint v.mem .read (a.gpr.get .rsp).toNat target.toBytes)
    (valid : target.toNat < 2^47)
    (x : UInt64) (n : Nat) (small : n < 2^64) (h : At a base x n b) :
    Reaches X (returned v a target ((update a)^[n] x)) (4*n+1) b v := by
  induction n generalizing x b with
  | zero =>
    obtain ⟨_,_,_,_,_,_,_,ret⟩ := encoded
    refine Slot.step codeAt.text codeAt.low ret h.rip fun _ _ _ plain restart =>
      nearReturn plain restart align low ?_ stack valid ?_
    · simp [h.values,regs,Table.get_set]
    rw [Reaches]
    exact ⟨rfl,rfl,h.df,congrArg (fun g : Table Gpr U64 => g.set .rsp (a.gpr.get .rsp + 8#64)) h.values⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply, show 4*(n+1)+1 = 4*n+1+4 by omega]
    exact tick codeAt h small fun _ after => ih _ (by omega) after

def answer (a : IntRegs) :=
  repeatAffine (word a .rdi) (word a .rsi) (word a .rdx) (word a .rcx)

def Executes (file : ByteArray) : Prop :=
  file.size = 22 ∧ ∀ (X : Setting) (v : MachineView) (a : IntRegs) (base : Nat) (target : U64),
    a.rip = pc base 0 → base + 22 < 2^47 →
    PointsTo v.kernel.space X.footprint v.mem .execute base (file.data.toList.map UInt8.toBitVec) →
    (a.gpr.get .rsp).toNat % 8 = 0 → (a.gpr.get .rsp).toNat < 2^47 →
    PointsTo v.kernel.space X.footprint v.mem .read (a.gpr.get .rsp).toNat target.toBytes →
    target.toNat < 2^47 →
    Reaches X (returned v a target (answer a)) (4*(word a .rsi).toNat + 4) a v

theorem verify {file : ByteArray} (eq : file = bytes) : Executes file := by
  subst file
  refine ⟨rfl, fun X v a base target rip room held align low stack valid => ?_⟩
  have codeAt : Loaded X v base := ⟨held,room⟩
  rw [answer, iterate]
  exact start (k := 4*(word a .rsi).toNat + 1) codeAt rip fun _ h =>
    iterations codeAt align low stack valid _ _ (UInt64.toNat_lt _) h

#print axioms verify

end RegisterLoop.Amd64
