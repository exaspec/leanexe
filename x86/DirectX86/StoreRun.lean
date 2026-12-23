module

public import DirectX86.CheckedStore
public import DirectX86.StoreCode
public import DirectX86.LoadFault

/-! Connect the fetch proof to the store and continuation in Talos.
The mapping of the destination is only needed on a successful access. -/

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def Writes (bytes handler : List UInt8) (i : Nat) (off : UInt32) (delta : Nat) : Prop :=
  ∀ {α : Type} (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α) (env : Wasm.HostEnv α)
    (s : Wasm.Locals) (rest : Wasm.Program) (a : UInt32) (word : UInt64),
    let source := Wasm.exec (fuel+1) m st {s with values := .i64 word :: .i32 a :: s.values}
      (.store64 off :: rest) env
    let result := {st with mem := st.mem.write64 (a+off) word}
    let bad := a.toNat + off.toNat + 8 > st.mem.pages * 65536
    st.mem.pages ≤ 65536 →
    source = (if bad then .Trap st "out of bounds memory access" else
      Wasm.exec (fuel+1) m result s rest env) ∧
    ∀ {X : Setting} {r : IntRegs} {v : MachineView} {start n : Nat}
      {sp : U64} {ws : Words} (pre post : List Byte),
      let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
      let dest := start + (pre.length+40) + delta
      At X start code sp n ws pre.length r v →
      i+1 < n → ws i = a.toUInt64 → ws (i+1) = word → PageCount X r v st.mem.pages →
      dest + 20 < 2^47 →
      (bad → PointsTo v.kernel.space X.footprint v.mem .execute dest (handler.map UInt8.toBitVec) →
        Reaches X (fun b w => w = v ∧ b.rip = pc dest 20 ∧ b.gpr.get .rax = 2 ∧ preserve r b)
          11 r v) ∧
      (∀ {base old}, ¬bad → Destination X v (r.gpr.get .r12) (sum a off) sp n start code.length base old →
        Reaches X (fun b w => At X start code sp n ws (pre.length+55) b w ∧
          preserve r b ∧ Stored X (sum a off + base) word.toBitVec v w) 12 r v)

theorem store_run {bytes : List UInt8} {i delta : Nat} {off : UInt32}
    (ok : storeOK (bytes.map UInt8.toBitVec) 0 i off (BitVec.ofNat 64 delta) = true) :
    Writes bytes failure i off delta := by
  intro α m fuel st env s rest a word source result bad fits
  refine ⟨?_, ?_⟩
  · unfold source bad result
    simp only [Wasm.exec, Wasm.execOne.eq_def]
    by_cases h : a.toNat + off.toNat + 8 > st.mem.pages * 65536 <;> simp only [h, ↓reduceIte]
  intro X r v start n sp ws pre post code dest init lt val arg count low
  have ops := store_inside ok pre post
  have eq : pc start (pre.length+40) + BitVec.ofNat 64 delta = pc dest 0 :=
    (BitVec.ofNat_add ..).symm
  have target : (pc start (pre.length+40) + BitVec.ofNat 64 delta).toNat < 2^47 := by
    rw [eq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  constructor
  · intro beyond handler
    refine Reaches.bind (k := 2) (store_choose init (by omega) val count fits target ops) ?_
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
  · intro base old valid data
    rw [← arg]
    exact store_success init lt val count fits target ops (Nat.le_of_not_lt valid) data

#print axioms store_run

end LeanExe.X86.Bounds
