module

public import DirectX86.ControlPlan

/-! Derive both function contracts from the compiler and the automatic
call-site plan. A caller provides memory for the two frames and the
combined budget. No execution hypothesis is required for the callee. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

def OutOfLine (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) : Prop :=
  let idx := m.imports.length+i
  let endPos := im.entries[idx+1]?.getD im.code.size
  ∃ entry j target child, im.entries[idx]? = some entry ∧
    m.funcs[j]? = some child ∧ im.entries[m.imports.length+j]? = some target ∧
    ImageCall m im.code im.entries e pos j child ∧
    let childEnd := im.entries[m.imports.length+j+1]?.getD im.code.size
    let size := readWord im.code (entry+34)
    let charge := readWord im.code (entry+1)
    let childSize := readWord im.code (target+34)
    let childCharge := readWord im.code (target+1)
    RejectsLinked e (pos+entry) (endPos-entry) size charge ∧
    ∀ args, ∃ y, WordResult m idx fn.numParams args y ∧ Continues m idx fn.numParams args y ∧
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
        {sp bp low inner p q balance : U64} {caller scratch saves tmp : Words},
        MappedCall e (pos+entry) (endPos-entry) size (size/8) X a v (base+entry) count sp bp p q
          balance caller args scratch →
        Subframe e (pos+target) (childEnd-target) childSize (childSize/8) X v (base+target)
          inner low bp p saves tmp →
        base+endPos ≤ low.toNat → (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
        Budget.restartSafe X.config → charge + childCharge ≤ balance.toNat →
        fn.numParams ≤ count → 0 < count →
        Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y) a v

theorem outOfLine {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}
    (image : compile m = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (cert : Control.Plan m im i fn) :
    OutOfLine m im e pos i fn := by
  obtain ⟨text, entries⟩ := im
  obtain ⟨j, child, called, entry, here, target, dest, plain, leaf, n, body, valid,
    h, pre, post, before, after, source, site⟩ := cert
  have callee := Image.call image same called leaf
  have total : ∀ ws, ∃ y, WordResult m (m.imports.length+j) child.numParams ws y ∧
      Continues m (m.imports.length+j) child.numParams ws y := by
    obtain ⟨_, _, _, _, _, _, run⟩ := callee
    intro ws
    obtain ⟨y, value, rest, _⟩ := run ws
    exact ⟨y, value, rest⟩
  obtain ⟨off, atEntry, _, fits, frame, reject⟩ := image_frame image same lookup
  have eq : off = entry := Option.some.inj (atEntry.symm.trans here)
  subst entry
  refine ⟨_, j, target, child, here, called, dest, callee, reject, ?_⟩
  simp only [checkFlow, here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left] at valid
  obtain ⟨⟨⟨⟨⟨stop, size⟩, space⟩, get⟩, put⟩, bytes⟩ := valid
  have within : off+38 + (argumentsBytes fn.numParams ++
      (body ++ Copy.normalBytes fn.numParams)).length ≤ text.size := by
    have extent : exitAt fn.numParams body = 38 + (15*fn.numParams + body.length + 39) := rfl
    have normal : (Copy.normalBytes fn.numParams).length = 19 := rfl
    simp only [List.length_append, Copy.argLength, normal]
    omega
  rw [same, e.sliceBytes _ _ (off+38) _ within, ← Nat.add_assoc pos off 38] at bytes
  have mapped : e.codeSlice (pos+off+38) (Copy.window fn.numParams body).length =
      Copy.window fn.numParams body := by
    unfold Disk.codeSlice Copy.window
    simp only [List.length_append, List.length_map] at bytes ⊢
    rw [bytes, List.map_append, List.map_append]
  rw [← stop, show off + (exitAt fn.numParams body + 21) - 21 =
    off + exitAt fn.numParams body by omega, ← Nat.add_assoc] at frame
  dsimp only
  rw [← stop, Nat.add_sub_cancel_left, size]
  intro args
  obtain ⟨_, _, vs, _, _, _, word⟩ := source.run lookup args total
  refine ⟨_, word, word.continues (fn := fn) (List.getElem?_eq_none (by omega))
    (by simpa using lookup) rfl, ?_⟩
  intro X a v base count sp bp low inner p q balance caller scratch saves tmp
    setup deeper below vec policy paid room existsSlot
  obtain ⟨y, exactResult, run⟩ := source.invoke lookup called callee.execution total dest plain
    site frame mapped ⟨get, put⟩ space setup deeper (by omega) vec policy paid room existsSlot
  rw [word.unique exactResult]
  exact run

theorem Artifacts.out_of_line {src : ByteArray} {m : Module} {o e : Disk}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compileObject src = .ok o.contents) :
    ∃ entries pos, o.entries = some entries ∧ locate o e .code = some pos ∧
      ∀ i fn, m.funcs[i]? = some fn →
        (Control.plan m ⟨o.text, entries⟩ i fn).isSome = true →
        OutOfLine m ⟨o.text, entries⟩ e pos i fn := by
  obtain ⟨entries, table, image⟩ := (files.compile_iff fits).mp compiled
  obtain ⟨_, _, pos, _, _, _, _, loc, _, same, _⟩ := files.installed
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← len] at same
  exact ⟨entries, pos, table, loc, fun _ _ lookup checked =>
    outOfLine image same lookup (Option.get _ checked)⟩

#print axioms outOfLine
#print axioms Artifacts.out_of_line

end LeanExe.X86.Link
