module

public import DirectX86.ControlSite
public import DirectX86.ControlSplice

/-! Execute the two straight-line intervals around an out-of-line call.
The checked target may have data-dependent native control flow. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

def wrapperOK (body : List UInt8) (entry k n slot count target : Nat)
    (before after : List UInt8) : Bool :=
  let text := Copy.window k body
  let off := 15*k+before.length
  slot + count ≤ n && 0 < count &&
    sliceOK text (15*k) before &&
    siteOK text (entry+38) off target slot (entry+exitAt k body) &&
    sliceOK text (off+24) after &&
    off+24+after.length == 15*k+body.length

theorem wrapperBody {m : Wasm.Module} {fn : Wasm.Function} {i : Nat}
    {image : ByteArray} {entries : Array Nat} {e : Disk} {pos target : Nat}
    {X : Setting} {a : IntRegs} {v : MachineView}
    {base entry k n slot steps more : Nat} {sp bp low p balance : U64}
    {saves scratch ws us vs : Words} {body before after : List UInt8} {y : UInt64}
    (correct : Execution m image entries e pos i fn) (lookup : m.funcs[i]? = some fn)
    (dest : entries[m.imports.length+i]? = some target)
    (plain : selected m (m.imports.length+i) fn.numParams = none)
    (first : Interval n ws us before steps)
    (value : WordResult m (m.imports.length+i) fn.numParams (fromSlot us slot) y)
    (last : Interval n (put us slot y) vs after more)
    (ok : wrapperOK body entry k n slot fn.numParams target before after = true) :
    let idx := m.imports.length+i
    let len := (entries[idx+1]?.getD image.size) - target
    let size := readWord image (target+34)
    let text := Copy.window k body
    At X (base+entry+38) text bp n ws (15*k) a v →
    PreparedCall e (pos+target) len size (size/8) X (prepare a slot) v (base+target)
      fn.numParams sp low p (addr (a.gpr.get .rsp) slot) balance saves (fromSlot ws slot) scratch →
    base+entry+exitAt k body < 2^47 →
    base+entry+38+text.length ≤ low.toNat → base+entry+38+text.length ≤ p.toNat →
    (p.toNat+8 ≤ bp.toNat ∨ bp.toNat + 8*n ≤ p.toNat) →
    Budget.restartSafe X.config → readWord image (target+1) ≤ balance.toNat →
    Path X (Copy.NestedResult X a v (base+entry) k n body low bp p balance vs) a v := by
  intro idx len size text start ready bound inStack inField apart policy paid
  simp only [wrapperOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨fit, space⟩, head⟩, atCall⟩, tail⟩, sizeEq⟩ := ok
  let off := 15*k+before.length
  have ctx : CallerFrame X a v (base+entry+38) n slot fn.numParams text ws p low := by
    refine ⟨?_, fit, space, inStack, inField, ?_⟩ <;> rw [start.2.1]
    · exact start.2.2
    · exact apart
  refine (inside first head start).bind ?_
  rintro b w ⟨atB, regs, changed⟩
  have prep := ready.arguments ctx regs (by rw [start.2.1]; exact changed)
    (by rw [start.2.1]; exact atB.2.2 : Cells X (base+entry+38) text (a.gpr.get .rsp) n us w)
  have old : CallerFrame X b w (base+entry+38) n slot fn.numParams text us p low := by
    refine ⟨?_, fit, space, inStack, inField, ?_⟩ <;> rw [atB.2.1]
    · exact atB.2.2
    · exact apart
  have temp : Temporaries e (pos+target) len (extraWords m idx fn) X w (base+target)
      fn.numParams sp low p (addr (b.gpr.get .rsp) slot) low scratch := by
    simp only [extraWords, idx, plain]
    exact ⟨prep.frame.empty, rfl, prep.fieldStack, prep.vectorStack⟩
  have loc : At X (base+(entry+38)) text bp n us off b w := by rw [← Nat.add_assoc]; exact atB
  obtain ⟨extent, site⟩ := siteWindow atCall loc (by omega)
  change off+24 ≤ text.length at extent
  have cover : base+(entry+38+off)+24 ≤ base+entry+38+text.length := by omega
  refine ((correct.window lookup dest site prep temp cover old).2 policy paid
    (Nat.le_refl _) y value).bind ?_
  rintro c u ⟨ret, cells, _⟩
  have lowBound := prep.below
  have touch := ret.nested old.old (by omega) lowBound
  rw [atB.2.1] at touch lowBound
  obtain ⟨rip, rsp, r12, r13, retained, _, _, _, field, _⟩ := ret
  rw [returnPC, ← Nat.add_assoc] at rip
  rw [rsp, atB.2.1] at cells
  have resume : At X (base+entry+38) text bp n (put us slot y) (off+24) c u :=
    ⟨rip, rsp.trans atB.2.1, cells⟩
  refine (inside last tail resume).bind ?_
  rintro d z ⟨⟨ip, top, final⟩, kept, writes⟩
  rw [sizeEq] at ip
  have mem := (touch.pre changed lowBound (Nat.le_refl _)).post writes lowBound (Nat.le_refl _)
  exact .done ⟨ip, top, (kept .r12 (by decide) (by decide)).trans
      (r12.trans (regs .r12 (by decide) (by decide))),
    (kept .r13 (by decide) (by decide)).trans (r13.trans (regs .r13 (by decide) (by decide))),
    (regs.retains.trans retained).trans kept.retains, mem, writes.field field apart, _, _, final⟩

#print axioms wrapperBody

end LeanExe.X86.Native.Control
