module

public import DirectX86.FrameReturn
public import DirectX86.Interval

/-! The two register saves immediately after budget deduction.
The code and stack cells stay available to a continuation. -/

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.FrameEntry
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def saveBytes : List Byte := [0x41, 0x54, 0x41, 0x55]

theorem saveOps :
    matchesOp saveBytes 0 2 (push .r12) = true ∧
    matchesOp saveBytes 2 2 (push .r13) = true := by decide +kernel

def saved (a : IntRegs) (ws : Words) : Words :=
  put (put ws 1 (UInt64.ofBitVec (a.gpr.get .r12))) 0 (UInt64.ofBitVec (a.gpr.get .r13))

def savedView (v : MachineView) (sp : U64) (a : IntRegs) : MachineView :=
  updated (updated v sp 1 (UInt64.ofBitVec (a.gpr.get .r12))) sp 0
    (UInt64.ofBitVec (a.gpr.get .r13))

def Saves (code : List Byte) : Prop :=
  ∀ (X : Setting) (v : MachineView) (a : IntRegs) (start : Nat)
    (pre post : List Byte) (sp : U64) (n : Nat) (ws : Words),
    let body := pre ++ (code ++ post)
    3 ≤ n →
    a.rip = pc start pre.length →
    a.gpr.get .rsp = sp + 16 →
    Cells X start body sp n ws v →
    Reaches X (fun b w =>
      At X start body sp n (saved a ws) (pre.length + 4) b w ∧
      b.gpr = a.gpr.set .rsp sp ∧ b.flags = a.flags ∧ w = savedView v sp a) 2 a v

theorem saves : Saves saveBytes := by
  intro X v a start pre post sp n ws body room rip rsp cells
  have one : 1 < n := by omega
  have zero : 0 < n := by omega
  have at1 : addr sp 1 = sp + 8 := rfl
  have at0 : addr sp 0 = sp := by simp [addr, disp, Bits.ofNat]
  have first := cells.update one (UInt64.ofBitVec (a.gpr.get .r12))
  have second := first.update zero (UInt64.ofBitVec (a.gpr.get .r13))
  obtain ⟨save12, save13⟩ := saveOps
  have write1 := cells.data 1 one .write (.inr rfl)
  have write0 := first.data 0 zero .write (.inr rfl)
  obtain ⟨al1, lo1⟩ := cells.limits one
  obtain ⟨al0, lo0⟩ := first.limits zero
  rw [at1] at write1 al1 lo1
  rw [at0] at write0 al0 lo0
  refine Slot.step cells.text cells.low (matches_inside save12 pre post) rip fun _ _ _ plain restarts =>
    .push plain restarts al1 lo1 ?_ write1 rfl ?_
  · rw [rsp, BitVec.add_assoc]
    rfl
  refine Slot.step first.text first.low (matches_inside save13 pre post) rfl fun _ _ _ plain restarts =>
    .push plain restarts al0 lo0 ?_ write0 rfl ?_
  · simp [IntRegs.set, Table.get_set]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, rfl, ?_⟩
  · simp [IntRegs.set, Table.get_set]
  · simpa [saved, updated, IntRegs.set, at1, at0, Table.get_set] using second
  · simp [IntRegs.set, Table.set_set]
  · simp [savedView, updated, IntRegs.set, at1, at0, Table.get_set]

#print axioms saves

end LeanExe.X86.FrameEntry

namespace LeanExe.X86.Native

theorem FrameContract.saves {fn : Wasm.Function} {extra size charge : Nat}
    {guardBytes reserve restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore) :
    FrameEntry.Saves (((reserve.drop 4).take 4).map UInt8.toBitVec) := by
  rw [h.allocation]
  exact FrameEntry.saves

#print axioms FrameContract.saves

end LeanExe.X86.Native

namespace LeanExe.X86.Budget
open LeanExe.X86.Link LeanExe.X86.FrameEntry

theorem Guarded.saves {m : Wasm.Module} {o e : Disk} (h : Guarded m o e) :
    ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
    ∀ i fn, m.funcs[i]? = some fn →
      let idx := m.imports.length + i
      ∃ off, entries[idx]? = some off ∧
        let stop := entries[idx+1]?.getD (o.length 1)
        off + 59 ≤ stop ∧ stop ≤ o.length 1 ∧
        Saves ((e.bytes (code + off + 21) 4).map UInt8.toBitVec) := by
  obtain ⟨entries, code, table, pos, _, all⟩ := h
  refine ⟨entries, code, table, pos, fun i fn found => ?_⟩
  obtain ⟨off, entry, len, fit, frame⟩ := all i fn found
  refine ⟨off, entry, len, fit, ?_⟩
  have run := frame.saves
  rw [e.split _ 4 17, List.drop_left' (by simp [Disk.bytes]), e.split _ 4 13,
    List.take_left' (by simp [Disk.bytes])] at run
  exact run

#print axioms Guarded.saves

end LeanExe.X86.Budget

namespace LeanExe.X86.FrameEntry
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.FrameExit

/-- At the end of the function, reuse the saved-cell invariant to
recover both original callee-saved registers and the return address. -/
theorem resume {X : Setting} {v : MachineView} {entry a : IntRegs} {start : Nat}
    {code : List Byte} {sp : U64} {n : Nat} {ws : Words}
    (returns : ReturnsToCaller code) (len : code.length = 5) (room : 3 ≤ n)
    (initial : entry.gpr.get .rsp = sp + 16)
    (atExit : At X start code sp n (saved entry ws) 0 a v)
    (valid : (ws 2).toBitVec.toNat < 2^47) :
    Reaches X (fun b w =>
      w = v ∧ b.rip = (ws 2).toBitVec ∧ b.flags = a.flags ∧
      b.gpr = ((a.gpr.set .r13 (entry.gpr.get .r13)).set .r12 (entry.gpr.get .r12)).set
        .rsp (entry.gpr.get .rsp + 8)) 3 a v := by
  obtain ⟨rip, rsp, cells⟩ := atExit
  have bound := cells.low
  have space := cells.room
  have slot (i : Nat) (lt : i < n) :
      PointsTo v.kernel.space X.footprint v.mem .read (sp.toNat + 8*i)
        (Bits.toBytes (saved entry ws i).toBitVec) := by
    rw [← cells.address lt]
    exact cells.data i lt _ (.inl rfl)
  have run := returns X v a start (entry.gpr.get .r13) (entry.gpr.get .r12) (ws 2).toBitVec
  dsimp only at run
  rw [rsp] at run
  rw [initial, BitVec.add_assoc]
  exact run rip (by omega) cells.text cells.aligned (by omega)
    (slot 0 (by omega)) (slot 1 (by omega)) (slot 2 (by omega)) valid

#print axioms resume

end LeanExe.X86.FrameEntry
