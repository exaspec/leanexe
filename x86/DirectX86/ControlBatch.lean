module

public import DirectX86.ControlSequence

/-! Reconstruct the complete body of a caller and lift the series
semantics through the Wasm invocation and the native frame. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

structure Batch (m : Module) (im : Native.Image) (i : Nat) (fn : Function) where
  entry : Nat
  here : im.entries[m.imports.length+i]? = some entry
  n : Nat
  body : List UInt8
  frame : checkFlow im.code im.entries (m.imports.length+i) fn.numParams n body = true
  params : fn.params = List.replicate fn.numParams .i64
  locals : fn.locals = []
  results : fn.results = [.i64]
  steps : Series m im entry fn.numParams n body (15*fn.numParams) 0 fn.body

def batch (m : Module) (im : Native.Image) (i : Nat) (fn : Function) :
    Option (Batch m im i fn) := do
  let k := fn.numParams
  let idx := m.imports.length+i
  let ⟨entry, here⟩ ← (im.entries[idx]?).attach
  let (n, body) := Dynamic.recover im.code im.entries idx k
  if ok : checkFlow im.code im.entries idx k n body ∧
      fn.params = List.replicate k .i64 ∧ fn.locals = [] ∧ fn.results = [.i64] then
    let steps ← series m im entry k n body (fn.body.length+1) (15*k) 0 fn.body
    return ⟨entry, here, n, body, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, steps⟩
  else none

variable {m : Module} {im : Native.Image} {e : Disk} {pos entry k n i : Nat}
    {body : List UInt8} {fn : Function}

theorem Series.result (s : Series m im entry k n body (15*k) 0 fn.body)
    (image : compile m = .ok im) (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn)
    (params : fn.params = List.replicate k .i64) (locals : fn.locals = [])
    (results : fn.results = [.i64]) (ws : Words) :
    ∃ vs, WordResult m (m.imports.length+i) k ws (vs k) ∧
      SegmentRun m im e pos entry k n body (15*k) fn.body ws vs := by
  obtain ⟨vs, extra, step, native⟩ := s.eval image same ws
  refine ⟨vs, ⟨extra, ?_⟩, native⟩
  intro α fuel st host
  have init : fn.toLocals (arguments k ws) = frame k 0 ws := by
    simp [Function.toLocals, locals, frame, Linear.values]
  have len : fn.numParams = (arguments k ws).reverse.length := by
    simp [Function.numParams, params, arguments]
  have other : m.imports[m.imports.length+i]? = none := List.getElem?_eq_none (by omega)
  simp only [Wasm.run, other, Nat.add_sub_cancel_left, lookup, len,
    List.take_length, List.reverse_reverse, init, step, results]
  rw [List.drop_length, List.append_nil]
  rfl

theorem SegmentRun.invoke {size charge extra : Nat} {args scratch vs : Words}
    {X : Setting} {a : IntRegs} {v : MachineView}
    {base count : Nat} {sp bp low p q balance : U64} {caller : Words}
    (run : SegmentRun m im e pos entry k n body (15*k) fn.body (Copy.placed scratch args k) vs)
    (frame : FrameContract fn extra size charge (e.bytes (pos+entry) 17)
      (e.bytes (pos+entry+17) 21) (e.bytes (pos+entry+exitAt k body) 21))
    (slice : e.codeSlice (pos+entry+38) (Copy.window k body).length = Copy.window k body)
    (checks : Copy.Checks k) (room : k < n)
    (setup : MappedCall e (pos+entry) (exitAt k body+21) size n X a v (base+entry)
      count sp bp p q balance caller args scratch)
    (reserve : Available m im e pos X v base bp low p (balance - Bits.ofNat 64 charge) fn.body)
    (below : base+entry+exitAt k body+21 ≤ low.toNat) (depth : low.toNat ≤ bp.toNat)
    (vec : q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat)
    (policy : Budget.restartSafe X.config) (paid : charge ≤ balance.toNat)
    (params : k ≤ count) (space : 0 < count) :
    Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args (vs k)) a v := by
  have lo : Copy.stop (base+entry) k body + 21 ≤ low.toNat := by
    rw [Copy.stop, Nat.add_assoc (base+entry) 38]
    exact below
  refine Copy.invokeNestedPath frame policy paid (setup.layout slice) checks params space room
    lo depth vec ?_
  intro b w init inst funds writes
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
  have ct : Context X b (base+entry+38) n (Copy.window k body) bp low p :=
    ⟨by omega, by omega, depth, apart, by rw [inst]; exact setup.instanceLow,
      by rw [inst]; exact setup.field, policy⟩
  have bound : base+entry+exitAt k body < 2^47 := by have := setup.funds.low; omega
  have av : Available m im e pos X w base bp low p (balance - Bits.ofNat 64 charge) fn.body := by
    intro j mem target atTarget child lookup
    obtain ⟨paid, cover, inner, low', bottom, saves, tmp, _, deeper, mapped, old, adj, field⟩ :=
      reserve j mem target atTarget child lookup
    have live := mapped.active setup.saves.room setup.stack writes
    have kernel : w.kernel = v.kernel := writes.kernel
    obtain ⟨regs, fresh⟩ := old.reuse kernel live.reserved.text
    exact ⟨paid, cover, inner, low', bottom, saves, tmp, regs, deeper, live, fresh, adj, field⟩
  refine (run ct bound av ⟨init, rfl, rfl, .refl, ⟨rfl, rfl, fun held _ _ => held⟩, funds⟩).bind ?_
  rintro d z ⟨⟨ip, top, cells⟩, ctx, dst, regs, mem, field⟩
  exact .done ⟨vs, rfl, ip, top, ctx, dst, regs, mem, field, _, _, cells⟩

#print axioms Series.result
#print axioms SegmentRun.invoke

end LeanExe.X86.Native.Control
