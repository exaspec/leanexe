module

public import DirectX86.CallAudit
public import DirectX86.CallThrough

/-! Recover the complete caller interval from the compiler theorem
and an executable mapping of the emitted text. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native
open LeanExe.X86.Link LeanExe.X86.Dispatch

theorem exitFacts {base pos stop size : Nat}
    (room : pos+24+21 ≤ stop) (fits : stop ≤ size) (low : base + size < 2^47) :
    let delta := Bits.ofNat 64 (stop-21-(pos+24))
    pc (base+pos+16) 8 + delta = pc base (stop-21) ∧
    (pc (base+pos+16) 8 + delta).toNat < 2^47 ∧ base+pos+24 < 2^47 := by
  let delta := Bits.ofNat 64 (stop-21-(pos+24))
  have dest : pc (base+pos+16) 8 + delta = pc base (stop-21) := by
    unfold pc delta Bits.ofNat
    rw [← BitVec.ofNat_add, show base+pos+16+8+(stop-21-(pos+24)) = base+(stop-21) by omega]
  have exitLow : (pc (base+pos+16) 8 + delta).toNat < 2^47 := by
    rw [dest]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  exact ⟨dest, exitLow, by omega⟩

theorem Audited.window {text : List UInt8} {entries : Array Nat} {p base : Nat}
    {X : Setting} {a : IntRegs} {v : MachineView}
    (ok : Audited text entries p) (rip : a.rip = pc (base+(p-11)) 0)
    (low : base + text.length < 2^47)
    (held : PointsTo v.kernel.space X.footprint v.mem .execute base (text.map UInt8.toBitVec)) :
    ∃ (target slot : Nat) (delta : U64),
      target ∈ entries ∧
      pc (base+(p-11)+16) 8 + delta = pc base (enclosingEnd entries text.length p - 21) ∧
      Window X a v (((text.map UInt8.toBitVec).drop (p-11)).take 24)
        base (p-11) target slot delta := by
  obtain ⟨start, target, slot, i, rfl, _, _, _, _, entry, _, prefixOK, after⟩ := ok
  obtain ⟨room, fits, _, _, _, _, suffixOK⟩ := after
  let stop := enclosingEnd entries text.length (start+11)
  change start+24+21 ≤ stop at room
  change stop ≤ text.length at fits
  let delta := Bits.ofNat 64 (stop-21-(start+24))
  rw [Nat.add_sub_cancel] at rip ⊢
  obtain ⟨dest, exitLow, bound⟩ := exitFacts room fits low
  refine ⟨target, slot, delta, Array.mem_iff_getElem?.mpr ⟨i, entry⟩, dest, ?_, ?_, ?_, rip,
    bound, exitLow, (held.drop start).take 24⟩
  · rw [List.take_take, ← List.map_drop, ← List.map_take]
    exact prefixOK
  · rw [List.drop_take, List.drop_drop, ← List.map_drop, ← List.map_take]
    exact suffixOK
  · rw [List.length_take, List.length_drop, List.length_map]
    omega

#print axioms Audited.window

end LeanExe.X86.Native
