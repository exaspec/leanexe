module

public import DirectX86.NullRead

/-! The data invariant is local to the remaining suffix. Unmarked
fields impose no bounds, contents or mapping obligation. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {X : Setting} {l : Layout} {s : Snapshot α}
  {r b : IntRegs} {v w : MachineView}

def address (s : Snapshot α) (k : UInt64) := low32 (s.ws 3 + k * 8)

structure EmptyFields (X : Setting) (l : Layout) (s : Snapshot α) (r : IntRegs)
    (v : MachineView) : Prop where
  mask : s.ls[6]? = some (.i64 (s.ws 7))
  object : s.ls[2]? = some (.i64 (s.ws 3))
  pages : s.st.mem.pages ≤ 65536
  low : l.start + l.pre.length + 6307 < 2^47
  fields : ∀ k, s.ws 9 ≤ k → k < s.ws 6 → bit (s.ws 7) k ≠ 0 →
    let a := address s k
    a.toNat + 8 ≤ s.st.mem.pages * 65536 ∧ s.st.mem.read64 (a + 0) = 0 ∧
    External X v (r.gpr.get .r12) (sum a 0) l.sp l.n s.st.mem.pages 0

theorem EmptyFields.frame (f : EmptyFields X l s r v) (regs : preserve r b)
    (out : Outside X l.sp l.n v w) : EmptyFields X l s b w := by
  refine ⟨f.mask, f.object, f.pages, f.low, ?_⟩
  intro k lo hi setBit
  obtain ⟨safe, nil, ext⟩ := f.fields k lo hi setBit
  exact ⟨safe, nil, ext.frame regs out⟩

theorem EmptyFields.next (f : EmptyFields X l s r v) (lt : s.ws 9 < s.ws 6) :
    EmptyFields X l s.inc r v := by
  refine ⟨?_, ?_, f.pages, f.low, ?_⟩
  · change (s.ls.set 8 _)[6]? = some (.i64 (s.ws 7))
    simpa [List.getElem?_set] using f.mask
  · change (s.ls.set 8 _)[2]? = some (.i64 (s.ws 3))
    simpa [List.getElem?_set] using f.object
  intro k lo hi setBit
  refine f.fields k ?_ hi setBit
  change (s.ws 9 + 1).toNat ≤ k.toNat at lo
  rw [UInt64.toNat_add] at lo
  change ((s.ws 9).toNat + 1) % 2^64 ≤ k.toNat at lo
  change (s.ws 9).toNat ≤ k.toNat
  change (s.ws 9).toNat < (s.ws 6).toNat at lt
  have bound := (s.ws 6).toNat_lt
  omega

theorem EmptyFields.skip (f : EmptyFields X l s r v) :
    EmptyFields X l s.skip r v :=
  ⟨f.mask, f.object, f.pages, f.low, f.fields⟩

theorem EmptyFields.nullRead (f : EmptyFields X l s r v) :
    EmptyFields X l s.nullRead r v := by
  refine ⟨?_, ?_, f.pages, f.low, f.fields⟩
  · change (s.ls.set 9 _)[6]? = some (.i64 (s.ws 7))
    simpa [List.getElem?_set] using f.mask
  · change (s.ls.set 9 _)[2]? = some (.i64 (s.ws 3))
    simpa [List.getElem?_set] using f.object

#print axioms EmptyFields.frame
#print axioms EmptyFields.next
#print axioms EmptyFields.nullRead

end LeanExe.X86.Loop
