module

public import DirectX86.ControlWrapper

/-! Use one mapped child frame for an out-of-line call. The body does
not assume that the source call was inlined or that the callee takes a
fixed number of machine steps. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

theorem budget_left {balance : U64} {outer inner : Nat}
    (paid : outer + inner ≤ balance.toNat) :
    inner ≤ (balance - Bits.ofNat 64 outer).toNat := by
  have le : (Bits.ofNat 64 outer).toNat ≤ outer := Nat.mod_le _ _
  change outer + inner ≤ BitVec.toNat balance at paid
  change BitVec.toNat (Bits.ofNat 64 outer) ≤ outer at le
  change inner ≤ BitVec.toNat (balance - Bits.ofNat 64 outer)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

theorem Splice.invoke {m : Wasm.Module} {fn child : Wasm.Function} {i j : Nat}
    {image : ByteArray} {entries : Array Nat} {e : Disk} {pos target : Nat}
    {X : Setting} {a : IntRegs} {v : MachineView}
    {base entry k n h count size charge extra : Nat} {sp bp low inner p q balance : U64}
    {caller args scratch saves tmp : Words} {body : List UInt8} {before after : Linear.Effect}
    {pre post : Wasm.Program}
    (s : Splice fn k n h (m.imports.length+j) child.numParams pre post before after)
    (lookup : m.funcs[i]? = some fn) (called : m.funcs[j]? = some child)
    (correct : Execution m image entries e pos j child)
    (total : ∀ ws, ∃ y, WordResult m (m.imports.length+j) child.numParams ws y ∧
      Continues m (m.imports.length+j) child.numParams ws y)
    (dest : entries[m.imports.length+j]? = some target)
    (plain : selected m (m.imports.length+j) child.numParams = none)
    (ok : wrapperOK body entry k n (k+h) child.numParams target before.code after.code = true)
    (frame : FrameContract fn extra size charge (e.bytes (pos+entry) 17)
      (e.bytes (pos+entry+17) 21) (e.bytes (pos+entry+exitAt k body) 21))
    (slice : e.codeSlice (pos+entry+38) (Copy.window k body).length = Copy.window k body)
    (checks : Copy.Checks k) (room : k < n) :
    let idx := m.imports.length+j
    let len := (entries[idx+1]?.getD image.size) - target
    let childSize := readWord image (target+34)
    MappedCall e (pos+entry) (exitAt k body+21) size n X a v (base+entry) count sp bp p q
      balance caller args scratch →
    Subframe e (pos+target) len childSize (childSize/8) X v (base+target) inner low bp p saves tmp →
    base+entry+exitAt k body+21 ≤ low.toNat →
    (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
    Budget.restartSafe X.config → charge + readWord image (target+1) ≤ balance.toNat →
    k ≤ count → 0 < count →
    ∃ y, WordResult m (m.imports.length+i) k args y ∧
      Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y) a v := by
  intro idx len childSize setup deeper below vec policy paid params space
  obtain ⟨us, y, vs, head, word, tail, result⟩ :=
    s.run lookup (Copy.placed scratch args k) total
  unfold WordResult at result
  rw [arguments_placed] at result
  have top := deeper.top
  have depth := deeper.stack
  let l := setup.layout slice
  have lo : Copy.stop (base+entry) k body + 21 ≤ low.toNat := by
    rw [Copy.stop, Nat.add_assoc (base+entry) 38]
    exact below
  refine ⟨vs k, result, Copy.invokeNestedPath frame policy (by omega) l checks params space room (Nat.le_refl _)
    lo (by omega) vec ?_⟩
  intro b w init inst funds writes
  have active := deeper.active setup.saves.room setup.stack writes
  have fit : k+h+child.numParams ≤ n ∧ 0 < child.numParams := by
    simp only [wrapperOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.1.1.1
  have text : base+entry+38 + (Copy.window k body).length ≤ base+entry+exitAt k body := by
    rw [Copy.windowLength, exitAt, Copy.exitOffset]
    omega
  have endCode : base+entry+exitAt k body+21 ≤ p.toNat := by
    rw [Nat.add_assoc]
    exact setup.codeField
  have apart : p.toNat+8 ≤ bp.toNat ∨ bp.toNat + 8*n ≤ p.toNat := by
    have := setup.fieldStack
    have := setup.stack
    omega
  have ctx : CallerFrame X b w (base+entry+38) n (k+h) child.numParams
      (Copy.window k body) (Copy.placed scratch args k) p low := by
    refine ⟨?_, fit.1, fit.2, by omega, by omega, ?_⟩ <;> rw [init.2.1]
    · exact init.2.2
    · exact apart
  have ready := active.prepareCall init.2.1 (by rw [inst]; exact setup.instanceLow)
    (by rw [inst]; exact setup.field) funds ctx
  have bound : base+entry+exitAt k body < 2^47 := by have := setup.funds.low; omega
  refine (wrapperBody correct called dest plain head word tail ok init ready bound
    (by omega) (by omega) apart policy (budget_left paid)).bind ?_
  exact fun _ _ done => .done ⟨vs, rfl, done⟩

#print axioms budget_left
#print axioms Splice.invoke

end LeanExe.X86.Native.Control
