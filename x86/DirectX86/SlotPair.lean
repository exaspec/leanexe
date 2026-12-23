module

public import DirectX86.SlotLower
public import DirectX86.HostCall

/-! Compose two arithmetic blocks across a real memory update. The
second block reads the value written by the first as its right operand. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Dispatch

theorem Reaches.bind {X : Setting} {P Q : IntRegs → MachineView → Prop}
    {n k : Nat} {a : IntRegs} {v : MachineView} (h : Reaches X P n a v)
    (next : ∀ b w, P b w → Reaches X Q k b w) : Reaches X Q (k+n) a v := by
  induction n generalizing a v with
  | zero => exact next _ _ h
  | succ n ih =>
    obtain ⟨bytes, i, rip, fetches, computes⟩ := h
    refine ⟨bytes, i, rip, fetches, fun _ _ _ plain restarts r o atReg =>
      (computes _ _ _ plain restarts r o atReg).mono ?_⟩
    rintro _ _ _ ⟨saved, b, same, later⟩
    exact ⟨saved, b, same, ih later⟩

end LeanExe.X86.Dispatch

namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

theorem Implements.computes {op : BinOp} {pos : Nat} {bytes : List UInt8}
    (h : Implements op pos bytes) (lhs rhs : UInt64) :
    Computes pos (bytes.map UInt8.toBitVec) lhs rhs (result op lhs rhs) := by
  obtain ⟨y, run, wasm⟩ := h.2 lhs rhs
  let m : Wasm.Module := { funcs := [] }
  have eq := @wasm Unit 0 m m.initialStore .empty [] [] []
  rw [source_step] at eq
  cases eq
  exact run

theorem source_pair (first second : BinOp) (x y z : UInt64) {α} (fuel : Nat) (m : Wasm.Module)
    (st : Wasm.Store α) (env : Wasm.HostEnv α) (ps ls rest : List Wasm.Value) :
    Wasm.exec (fuel+1) m st ⟨ps, ls, .i64 z :: .i64 y :: .i64 x :: rest⟩
        [source first, source second] env =
      .Fallthrough st ⟨ps, ls, .i64 (result second x (result first y z)) :: rest⟩ := by
  simp only [Wasm.exec, source_step]

def Pair (pos : Nat) (one two : List Byte) (x y z mid out : UInt64) : Prop :=
  ∀ (X : Setting) (v : MachineView) (a : IntRegs) (start : Nat),
    let p := a.gpr.get .rsp + disp pos
    let q := a.gpr.get .rsp + disp (pos+1)
    let r := a.gpr.get .rsp + disp (pos+2)
    let pc2 := start + one.length
    v.kernel.space.Apart →
    a.rip = pc start 0 → pc2 + two.length < 2^47 →
    pc2 + two.length ≤ p.toNat →
    PointsTo v.kernel.space X.footprint v.mem .execute start one →
    PointsTo v.kernel.space X.footprint v.mem .execute pc2 two →
    p.toNat % 8 = 0 → q.toNat = p.toNat + 8 → r.toNat = q.toNat + 8 → r.toNat < 2^47 →
    PointsTo v.kernel.space X.footprint v.mem .read p.toNat (Bits.toBytes x.toBitVec) →
    PointsTo v.kernel.space X.footprint v.mem .write p.toNat (Bits.toBytes x.toBitVec) →
    PointsTo v.kernel.space X.footprint v.mem .read q.toNat (Bits.toBytes y.toBitVec) →
    PointsTo v.kernel.space X.footprint v.mem .write q.toNat (Bits.toBytes y.toBitVec) →
    PointsTo v.kernel.space X.footprint v.mem .read r.toNat (Bits.toBytes z.toBitVec) →
    Reaches X (fun c u => ∃ b w, Outcome mid z start one.length q a v b w ∧
        Outcome out mid pc2 two.length p b w c u ∧
        PointsTo u.kernel.space X.footprint u.mem .read p.toNat (Bits.toBytes out.toBitVec)) 8 a v

theorem pair {pos : Nat} {one two : List Byte} {x y z mid out : UInt64}
    (h1 : Computes (pos+1) one y z mid) (h2 : Computes pos two x mid out) :
    Pair pos one two x y z mid out := by
  intro X v a start p q r pc2 apart rip low before code1 code2 align next last fits
    readX writeX readY writeY readZ
  have alignQ : q.toNat % 8 = 0 := by omega
  have lowQ : q.toNat < 2^47 := by omega
  have separate : pc2 + two.length ≤ q.toNat := by omega
  have run := h1 X v a start rip (by omega) code1 alignQ last fits readY writeY readZ
  refine run.bind (k := 4) fun b w first => ?_
  obtain ⟨here, regs, mem⟩ := first
  have sp : b.gpr.get .rsp = a.gpr.get .rsp := by simp [regs, Table.get_set]
  have use := h2 X w b pc2
  dsimp only at use
  rw [sp] at use
  have loaded := readY.store (bytes := Bits.toBytes mid.toBitVec) writeY apart (by exact Nat.le_refl _)
  rw [show (Bits.toBytes mid.toBitVec).length = 8 by rfl,
    show (Bits.toBytes y.toBitVec).drop 8 = [] by rfl, List.append_nil] at loaded
  have gap : p.toNat + (Bits.toBytes x.toBitVec).length ≤ q.toNat := by
    change p.toNat + 8 ≤ q.toNat
    omega
  subst w
  have run2 := use here low (code2.store_outside apart (.inl separate)) align next
    lowQ (readX.store_outside apart (.inl gap)) (writeX.store_outside apart (.inl gap)) loaded
  refine run2.mono fun c u second => ⟨b, _, ⟨here, regs, rfl⟩, second, ?_⟩
  have vx := readX.store_outside (start := q.toNat) (more := Bits.toBytes mid.toBitVec) apart (.inl gap)
  have wx := writeX.store_outside (start := q.toNat) (more := Bits.toBytes mid.toBitVec) apart (.inl gap)
  have saved := vx.store (bytes := Bits.toBytes out.toBitVec) wx apart (by exact Nat.le_refl _)
  rw [show (Bits.toBytes out.toBitVec).length = 8 by rfl,
    show (Bits.toBytes x.toBitVec).drop 8 = [] by rfl, List.append_nil] at saved
  rw [second.2.2]
  exact saved

#print axioms pair

end LeanExe.X86.Slot
