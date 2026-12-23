module

public import DirectX86.CheckedLoad
public import DirectX86.LoadFault

/-! Connect the fetch proof to the store and continuation in Talos.
The mapping of the data word is only needed on a successful access. -/

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def Runs (bytes handler : List UInt8) (i : Nat) (off : UInt32) (delta : Nat) : Prop :=
  ∀ {α : Type} (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α)
    (s : Wasm.Locals) (rest : Wasm.Program) (a : UInt32),
    let source := Wasm.exec (fuel+1) m st {s with values := .i32 a :: s.values}
      (.load64 off :: rest) env
    let result := st.mem.read64 (a+off)
    let bad := a.toNat + off.toNat + 8 > st.mem.pages * 65536
    st.mem.pages ≤ 65536 →
    source = (if bad then .Trap st "out of bounds memory access" else
      Wasm.exec (fuel+1) m st {s with values := .i64 result :: s.values} rest env) ∧
    ∀ {X : Setting} {r : IntRegs} {v : MachineView} {start n : Nat}
      {sp : U64} {ws : Words} (pre post : List Byte),
      let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
      let dest := start + (pre.length+40) + delta
      At X start code sp n ws pre.length r v →
      i < n → ws i = a.toUInt64 → PageCount X r v st.mem.pages →
      dest + 20 < 2^47 →
      (bad → PointsTo v.kernel.space X.footprint v.mem .execute dest (handler.map UInt8.toBitVec) →
        Reaches X (fun b w => w = v ∧ b.rip = pc dest 20 ∧ b.gpr.get .rax = 2 ∧ preserve r b)
          11 r v) ∧
      (¬bad → Mapped X v (r.gpr.get .r12) (sum a off) result →
        Reaches X (fun b w => At X start code sp n (put ws i result) (pre.length+55) b w ∧
          preserve r b ∧ Outside X sp n v w) 12 r v)

theorem run {bytes : List UInt8} {i delta : Nat} {off : UInt32}
    (ok : checked (bytes.map UInt8.toBitVec) 0 i off (BitVec.ofNat 64 delta) = true) :
    Runs bytes failure i off delta := by
  intro α m fuel st env s rest a source result bad fits
  refine ⟨?_, ?_⟩
  · unfold source
    rw [load64 m fuel st s env rest a off fits (Flags.ofBits 0)]
    exact ite_congr (propext (taken a off 8 fits (Flags.ofBits 0))) (fun _ => rfl) (fun _ => rfl)
  intro X r v start n sp ws pre post code dest init lt val count low
  have ops := inside ok pre post
  have eq : pc start (pre.length+40) + BitVec.ofNat 64 delta = pc dest 0 :=
    (BitVec.ofNat_add ..).symm
  have target : (pc start (pre.length+40) + BitVec.ofNat 64 delta).toNat < 2^47 := by
    rw [eq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  constructor
  · intro beyond handler
    refine Reaches.bind (k := 2) (choose init lt val count fits target ops) ?_
    rintro c w ⟨same, rip, saved, _⟩
    subst w
    have next : c.rip = pc dest 0 := by
      rw [rip, nextPC]
      exact (ite_eq_left beyond).trans eq
    have mem : PointsTo v.kernel.space X.footprint v.mem .execute dest
        ([] ++ (failure.map UInt8.toBitVec ++ [])) := by simpa using handler
    refine (handle [] [] mem low (by change dest + 10 < 2^47; omega) next).mono ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, by simp [IntRegs.set, Table.get_set], ?_⟩
    intro g ne nc nd
    simpa [IntRegs.set, Table.get_set, ne] using saved g ne nc nd
  · intro valid data
    exact success init lt val count fits target ops (Nat.le_of_not_lt valid) data

#print axioms run

end LeanExe.X86.Bounds
