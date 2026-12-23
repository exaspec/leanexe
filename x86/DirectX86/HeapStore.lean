module

public import DirectX86.HeapLoad
public import DirectX86.PieceStore

@[expose] public section

namespace LeanExe.X86.Memory
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv

set_option maxRecDepth 12000

open _root_.X86.Insn Execution Native.Interval

variable {s : WpEnv} {x : InstrState} {a : IntRegs} {Q : IntRegs → Contents → Prop}
  {p : U64} {n : UInt8}

def writeOp (n : UInt8) : Instr :=
  let dst := addr (some .rax) 0
  let size := if n == 8 then Size.b64 else if n == 4 then Size.b32 else Size.b8
  .move (.mov size (.mem dst (.reg (.low .rcx))))

theorem writeEncoding (ok : ScalarWidth n) :
    (writeBytes n).map UInt8.toBitVec ∈ Native.Bytes.portable (writeOp n) := by
  rcases ok with rfl|rfl|rfl <;> decide +kernel

theorem storeAt {old} (ok : ScalarWidth n)
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (eq : a.gpr.get .rax = p) (low : p.toNat + n.toNat ≤ 2^47) (apart : s.space.Apart)
    (held : PointsTo s.space s.footprint x.mem .write p.toNat old) (size : old.length = n.toNat)
    (k : Q a (s.space.store x.mem p.toNat (Bits.toBytes ((a.gpr.get .rcx).setWidth (8*n.toNat))))) :
    s.Computes (writeOp n) a x Q := by
  rintro r o rfl
  rcases ok with rfl|rfl|rfl
  all_goals
    refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (r' := r) (viaA eq) ?_))))))
    refine unalignedStore (v := (r.gpr.get .rcx).setWidth _) plain restarts rfl
      (by decide) (by decide) low o apart held size ⟨rfl,_,rfl,k⟩

#print axioms storeAt

end LeanExe.X86.Memory
