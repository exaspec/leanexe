module

public import DirectX86.Effective
public import DirectX86.PieceLoad

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

open _root_.X86.Insn Execution Native.Interval

variable {s : WpEnv} {x : InstrState} {a : IntRegs} {Q : IntRegs → Contents → Prop}
  {p : U64} {n : UInt8}

theorem viaA {env : Sem.Env} {r : Regs} (eq : r.gpr.get .rax = p) :
    effectiveAddress (addr (some .rax) 0) env r = .ret (p,r) :=
  effective (by change r.gpr.get .rax + 0#64 = p; rw [BitVec.add_zero,eq])

def readOp (n : UInt8) : Instr :=
  let src := addr (some .rax) 0
  if n == 8 then .move (.mov .b64 (.reg (.low .rax) (.mem src)))
  else if n == 4 then .move (.mov .b32 (.reg (.low .rax) (.mem src)))
  else .move (.extend .unsigned .b32 .rax .b8 (.mem src))

theorem readEncoding (ok : ScalarWidth n) :
    (readBytes n).map UInt8.toBitVec ∈ Native.Bytes.portable (readOp n) := by
  rcases ok with rfl|rfl|rfl <;> decide +kernel

theorem loadAt {v : Bits (8*n.toNat)} (ok : ScalarWidth n)
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (eq : a.gpr.get .rax = p) (low : p.toNat + n.toNat ≤ 2^47)
    (held : PointsTo s.space s.footprint x.mem .read p.toNat v.toBytes)
    (k : Q (a.set .rax (v.setWidth 64)) x.mem) :
    s.Computes (readOp n) a x Q := by
  rintro r o rfl
  rcases ok with rfl|rfl|rfl
  · refine .bind (.done rfl (.bind (.bind (.bind (.done (r' := r) (viaA eq) ?_)))))
    refine unalignedLoad plain restarts rfl (by decide) (by decide) low o held ?_
    have wide : ((v.setWidth 32).setWidth 64) = v.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      have h : BitVec.toNat v < 256 := v.isLt
      simp only [BitVec.toNat_setWidth]
      omega
    rw [← wide] at k
    exact ⟨rfl, _, rfl, k⟩
  all_goals
    refine .bind (.done rfl (.bind (.bind (.bind (.done (r' := r) (viaA eq) ?_)))))
    exact unalignedLoad plain restarts rfl (by decide) (by decide) low o held ⟨rfl, _, rfl, k⟩

#print axioms loadAt

end LeanExe.X86.Memory
