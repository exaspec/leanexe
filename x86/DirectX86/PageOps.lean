module

public import DirectX86.DataOps
public import DirectX86.GeneralOps
public import DirectX86.InstanceState

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open _root_.X86.Insn _root_.X86.User.WpEnv Wasm

theorem capacity_le (m : Module) : capacity m ≤ 65536 := by
  unfold capacity Module.memoryCap
  split
  · split
    · split
      · exact Nat.min_le_right _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem Shape.pages_le {α : Type} {m : Module} {st : Store α} (h : Shape m st) :
    st.mem.pages ≤ 65536 := Nat.le_trans h.limit (capacity_le m)

theorem pageBits {p : Nat} (fit : p ≤ 65536) :
    Bits.ofNat 64 p = (UInt32.ofNat p).toUInt64.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [Bits.ofNat]
  omega

def compareCap : Instr := .arithmetic
  (.cmp .b64 (.reg (.low .rax) (.mem (Memory.addr (some .r12) 16))))

theorem compareCapacity {s : WpEnv} {a : IntRegs} {x : InstrState}
    {Q : IntRegs → Contents → Prop} {cap : U64}
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (aligned : (a.gpr.get .r12 + 16).toNat % 8 = 0)
    (low : (a.gpr.get .r12 + 16).toNat < 2^47)
    (held : PointsTo s.space s.footprint x.mem .read (a.gpr.get .r12 + 16).toNat cap.toBytes)
    (k : Q {a with flags := compareFlags (a.gpr.get .rax) cap a.flags} x.mem) :
    s.Computes compareCap a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl (.bind (.bind (.bind (.done (r' := r)
    (Memory.effective (base := some .r12) (d := 16) rfl) ?_)))))
  exact Dispatch.loadData plain restarts aligned low o held ⟨rfl,_,rfl,k⟩

theorem grow_above (delta : UInt32) {cur cap : Nat} (fit : cur ≤ 65536) (limit : cap ≤ 65536)
    (f : Flags) :
    Cond.above.holds (compareFlags (delta.toUInt64.toBitVec + Bits.ofNat 64 cur)
      (Bits.ofNat 64 cap) f) = true ↔ cap < cur + delta.toNat := by
  rw [Bounds.above]
  have := delta.toNat_lt
  simp [Bits.ofNat,Bits.toNat,BitVec.toNat_add]
  omega

#print axioms compareCapacity
#print axioms grow_above

end LeanExe.X86.Execution
