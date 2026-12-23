module

public import DirectX86.Budget
public import DirectX86.SlotOps

/-! The unsigned end comparison in Native.access. Both operands of cmp
are 64-bit, including on the last page of a full 4 GiB memory. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch

def endAddr (a off : UInt32) (width : UInt8) : U64 :=
  BitVec.ofNat 64 a.toNat + BitVec.ofNat 64 off.toNat + BitVec.ofNat 64 width.toNat

def limit (pages : Nat) : U64 := (BitVec.ofNat 64 pages) <<< 16

theorem endNat (a off : UInt32) (width : UInt8) :
    (endAddr a off width).toNat = a.toNat + off.toNat + width.toNat := by
  have ha := a.toNat_lt
  have ho := off.toNat_lt
  have hw := width.toNat_lt
  simp only [endAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem limitNat {pages : Nat} (ok : pages ≤ 65536) :
    (limit pages).toNat = pages * 65536 := by
  simp only [limit, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem above (x y : U64) (f : Flags) :
    Cond.above.holds (compareFlags x y f) = true ↔ y.toNat < x.toNat := by
  have cf := Budget.carry x y f
  have zf : (compareFlags x y f).zf = true ↔ x.toNat = y.toNat := by
    change ((x - y) == 0#64) = true ↔ _
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_sub]
    change _ = 0 ↔ BitVec.toNat x = BitVec.toNat y
    omega
  change (!((compareFlags x y f).cf || (compareFlags x y f).zf)) = true ↔ _
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  rw [neg, Bool.or_eq_true_iff, cf, zf]
  omega

theorem taken (a off : UInt32) (width : UInt8) {pages : Nat} (ok : pages ≤ 65536) (f : Flags) :
    Cond.above.holds (compareFlags (endAddr a off width) (limit pages) f) = true ↔
      a.toNat + off.toNat + width.toNat > pages * 65536 := by
  rw [above, endNat, limitNat ok]

/-- On the fall-through path a 32-bit address addition is exact. -/
theorem address {a off : UInt32} {width : UInt8} {pages : Nat}
    (ok : pages ≤ 65536) (positive : 0 < width.toNat) {f : Flags}
    (skip : Cond.above.holds (compareFlags (endAddr a off width) (limit pages) f) = false) :
    (a + off).toNat = a.toNat + off.toNat := by
  have h := taken a off width ok f
  have safe : a.toNat + off.toNat + width.toNat ≤ pages * 65536 :=
    Nat.le_of_not_lt (fun gt => by have := h.mpr gt; rw [skip] at this; contradiction)
  rw [UInt32.toNat_add]
  omega

def cmp : Instr := .arithmetic (.cmp .b64 (.reg (.low .rcx) (.reg (.low .rdx))))

theorem compares {s : WpEnv} {r : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (k : Q { r with flags := compareFlags (r.gpr.get .rcx) (r.gpr.get .rdx) r.flags } x.mem) :
    s.Computes cmp r x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

#print axioms taken
#print axioms address
#print axioms compares

end LeanExe.X86.Bounds
