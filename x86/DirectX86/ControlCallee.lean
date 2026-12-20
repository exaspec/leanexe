module

public import DirectX86.ControlReserve
public import DirectX86.ControlShape

/-! A checked caller may issue arbitrarily many sequential calls. Its
client reserves the maximum stack footprint and enough budget for
each callee separately, since a successful RET refunds that charge. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

def ManyCalls (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) : Prop :=
  let idx := m.imports.length+i
  let endPos := im.entries[idx+1]?.getD im.code.size
  ∃ entry, im.entries[idx]? = some entry ∧
    let size := readWord im.code (entry+34)
    let charge := readWord im.code (entry+1)
    RejectsLinked e (pos+entry) (endPos-entry) size charge ∧
    ∀ args, ∃ y, WordResult m idx fn.numParams args y ∧ Continues m idx fn.numParams args y ∧
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
        {sp bp low p q balance : U64} {caller scratch : Words},
        MappedCall e (pos+entry) (endPos-entry) size (size/8) X a v (base+entry) count sp bp p q
          balance caller args scratch →
        Control.Available m im e pos X v base bp low p (balance - Bits.ofNat 64 charge) fn.body →
        base+endPos ≤ low.toNat → low.toNat ≤ bp.toNat →
        (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
        Budget.restartSafe X.config → charge ≤ balance.toNat →
        fn.numParams ≤ count → 0 < count →
        Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y) a v

def Callable (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) : Prop :=
  if im.verifyCall m i fn then ImageCall m im.code im.entries e pos i fn
  else ManyCalls m im e pos i fn

variable {m : Module} {im : Native.Image} {e : Disk} {pos i target : Nat} {fn : Function}

theorem Callable.value (correct : Callable m im e pos i fn) (ws : Words) :
    ∃ y, WordResult m (m.imports.length+i) fn.numParams ws y ∧
      Continues m (m.imports.length+i) fn.numParams ws y := by
  unfold Callable at correct
  split at correct
  · obtain ⟨_, _, _, _, _, _, run⟩ := correct
    obtain ⟨y, r, c, _⟩ := run ws
    exact ⟨y, r, c⟩
  · obtain ⟨_, _, _, run⟩ := correct
    obtain ⟨y, r, c, _⟩ := run ws
    exact ⟨y, r, c⟩

def OnReturn (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) (d : Control.Depth) : Prop :=
  let idx := m.imports.length+i
  let endPos := im.entries[idx+1]?.getD im.code.size
  ∃ entry, im.entries[idx]? = some entry ∧
    let size := readWord im.code (entry+34)
    let charge := readWord im.code (entry+1)
    RejectsLinked e (pos+entry) (endPos-entry) size charge ∧
    ∀ args y, Control.Yields m idx fn.numParams args y d →
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
        {sp bp low p q balance : U64} {caller scratch : Words},
        MappedCall e (pos+entry) (endPos-entry) size (size/8) X a v (base+entry) count sp bp p q
          balance caller args scratch →
        Control.Available m im e pos X v base bp low p (balance - Bits.ofNat 64 charge) (fn.body ++ Control.sites fn) d →
        base+endPos ≤ low.toNat → low.toNat ≤ bp.toNat →
        (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
        Budget.restartSafe X.config → charge ≤ balance.toNat →
        fn.numParams ≤ count → 0 < count →
        Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y) a v

def Usable (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) (d : Control.Depth := .unlimited) : Prop :=
  if im.verifyCall m i fn then ImageCall m im.code im.entries e pos i fn
  else OnReturn m im e pos i fn d

theorem Callable.usable (ok : Callable m im e pos i fn) : Usable m im e pos i fn := by
  unfold Callable at ok
  unfold Usable
  split
  · rename_i yes
    rw [ite_eq_left yes] at ok
    exact ok
  · rename_i no
    rw [ite_eq_right no] at ok
    obtain ⟨off, here, reject, run⟩ := ok
    refine ⟨off, here, reject, ?_⟩
    intro ws y result X a v base count sp bp low p q balance caller scratch init space
    obtain ⟨z, value, _, native⟩ := run ws
    have eq := result.agrees value
    subst z
    obtain ⟨r, covers, backed⟩ := space
    exact native init ⟨r, fun j mem => covers j (List.mem_append_left _ mem), backed⟩

theorem Usable.window {d : Control.Depth} (correct : Usable m im e pos i fn d) (lookup : m.funcs[i]? = some fn)
    (dest : im.entries[m.imports.length+i]? = some target) :
    let idx := m.imports.length+i
    let len := (im.entries[idx+1]?.getD im.code.size) - target
    let size := readWord im.code (target+34)
    let charge := readWord im.code (target+1)
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {bytes code : List Byte}
      {base off slot start slots : Nat} {sp frame p balance low bottom delta : U64}
      {saves ws scratch tmp : Words} {y : UInt64},
      let q := addr (a.gpr.get .rsp) slot
      let count := max fn.numParams 1
      let args := fromSlot ws slot
      Window X a v bytes base off target slot delta →
      PreparedCall e (pos+target) len size (size/8) X (prepare a slot) v (base+target)
        count sp frame p q balance saves args scratch →
      Temporaries e (pos+target) len (extraWords m idx fn) X v (base+target)
        count sp frame p q bottom tmp →
      base+off+24 ≤ start+code.length →
      CallerFrame X a v start slots slot count code ws p low →
      low.toNat ≤ bottom.toNat → base+target+len ≤ low.toNat →
      (im.verifyCall m i fn ≠ true → Control.Available m im e pos X v base frame low p
        (balance - Bits.ofNat 64 charge) (fn.body ++ Control.sites fn) d) →
      Budget.restartSafe X.config → charge ≤ balance.toNat →
      Control.Yields m idx fn.numParams args y d →
      Path X (fun b w =>
        Returned X a v (pc (base+off) 24) p q balance low count args y b w ∧
        Cells X start code (b.gpr.get .rsp) slots (put ws slot y) w) a v := by
  intro idx len size charge X a v bytes code base off slot start slots sp frame p balance
    low bottom delta saves ws scratch tmp y q count args site ready temp covers context
    below cover reserve policy paid word
  unfold Usable at correct
  split at correct
  · have total := correct
    obtain ⟨_, _, _, _, _, _, run⟩ := total
    obtain ⟨z, result, _, _⟩ := run args
    have eq := word.agrees result
    subst z
    have inner : CallerFrame X a v start slots slot count code ws p bottom :=
      ⟨context.old, context.fits, context.space, context.text.trans below,
        context.field, context.disjoint⟩
    refine ((correct.execution.window lookup dest site ready temp covers inner).2
      policy paid (Nat.le_max_left _ _) y result).bind ?_
    rintro b w ⟨⟨rip, rsp, ctx, dst, regs, ax, ker, tr, funds, data, mem⟩, cells, _⟩
    exact .done ⟨⟨rip, rsp, ctx, dst, regs, ax, ker, tr, funds, data,
      fun held sep => mem held (by omega)⟩, cells⟩
  rename_i child
  obtain ⟨entry, here, _, full⟩ := correct
  rw [dest] at here
  cases here
  have stack := covers.trans context.text
  have budget := covers.trans context.field
  have vector := covers.trans (context.old.vector context.space context.fits).before
  have adj := temp.adjacent
  have fit := ready.stack
  have bound := site.fits
  have old := reserve child
  have index : slot < slots := by have := context.space; have := context.fits; omega
  have leads : sp.toNat + 24 ≤ q.toNat := by
    have top : a.gpr.get .rsp = sp + 24 := by simpa [prepare, Table.get_set] using ready.rsp
    have r := ready.saves.room
    change BitVec.toNat sp + 8*3 < 2^47 at r
    have h : (a.gpr.get .rsp).toNat = sp.toNat + 24 := by
      rw [top]
      simp [BitVec.toNat_add]
      omega
    unfold q
    rw [context.old.address index, h]
    omega
  refine .more (setup site.prefixOK site.atStart (by omega) (site.code.take 16)) ?_
  rintro b _ ⟨rfl, regs, op⟩
  have prepared := ready.regs regs
  refine .more (prepared.enter op) ?_
  rintro c u ⟨entered, mapped⟩
  have av : Control.Available m im e pos X u base frame low p
      (balance - Bits.ofNat 64 charge) (fn.body ++ Control.sites fn) d := by
    obtain ⟨r, ok, backing⟩ := old
    exact ⟨r, ok, backing.refresh entered.2.kernel fun text lo _ =>
      entered.2.keep text (.inl (by omega))⟩
  have lo : base+(im.entries[m.imports.length+i+1]?.getD im.code.size) ≤ low.toNat := by
    unfold len idx at cover
    omega
  refine (full args y word mapped av lo (by omega) (.inr leads) policy paid
    (Nat.le_max_left _ _) context.space).bind ?_
  intro d t done
  have resumed := prepared.resume (site := base+off+11) entered (by omega) done
  refine .more (site.success regs resumed stack budget vector) ?_
  intro l z ret
  exact .done ⟨ret, ret.frame context.old index context.space context.text
    context.field context.disjoint⟩

#print axioms Callable.value
#print axioms Callable.usable
#print axioms Usable.window

end LeanExe.X86.Link
