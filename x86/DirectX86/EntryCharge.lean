module

public import DirectX86.Resource

@[expose] public section

open X86 X86.User X86.Demo

namespace LeanExe.X86.Execution
open Dispatch Slot Native

def stopOffset (im : Native.Image) (i : Nat) : Nat :=
  im.entries[i+1]?.getD im.code.size

def chunk (im : Native.Image) (off len : Nat) : List UInt8 :=
  (im.code.data.toList.drop off).take len

variable {α : Type} {X : Setting} {s : Site} {m : Wasm.Module} {im : Native.Image}
    {i off : Nat} {fn : Wasm.Function} {h : Host α} {args : List Wasm.Value}
    {st : Wasm.Store α} {x : Machine}

theorem frame_at (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (entry : im.entries[m.imports.length+i]? = some off) :
    let idx := m.imports.length+i
    let stop := stopOffset im idx
    off + 59 ≤ stop ∧ stop ≤ im.code.size ∧
      FrameContract fn (extraWords m idx fn) (readWord im.code (off+34)) (charge m im idx)
        (chunk im off 17) (chunk im (off+17) 21) (chunk im (stop-21) 21) := by
  have ok := (compile_function built found).1
  simp only [Image.frameOK, entry, Bool.and_eq_true, decide_eq_true_eq,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop] at ok
  obtain ⟨⟨lo, hi⟩, checks⟩ := ok
  let stop := stopOffset im (m.imports.length+i)
  change off + 59 ≤ stop at lo
  change stop ≤ im.code.size at hi
  change checkFrame _ _ _ _ _ _ ((im.code.data.toList.drop (stop-21)).take (stop-(stop-21))) =
    true at checks
  rw [show off + 17 - off = 17 by omega, show off + 38 - (off+17) = 21 by omega,
      show stop - (stop-21) = 21 by omega] at checks
  refine ⟨lo, hi, ?_⟩
  simp only [charge, show ¬ m.imports.length+i < m.imports.length by omega, ↓reduceIte,
    entry, Option.getD_some]
  exact frameContract checks

theorem Installed.slice {v : MachineView} (mapped : Installed X v s im) (pos len : Nat) :
    PointsTo v.kernel.space X.footprint v.mem .execute (s.code+pos)
      ((chunk im pos len).map UInt8.toBitVec) := by
  simpa only [chunk, List.map_drop, List.map_take] using (mapped.drop pos).take len

theorem rejected (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (call : Ready m im (m.imports.length+i) X s args st x.a x.v)
    (short : s.budget.toNat < charge m im (m.imports.length+i)) :
    Reaches X (fun b w => w = x.v ∧ b.flags.df = x.a.flags.df ∧ b.rip = s.returnTo ∧
      b.gpr = (x.a.gpr.set .rax 4).set .rsp (x.a.gpr.get .rsp + 8)) 5 x.a x.v := by
  obtain ⟨off, entry, rip⟩ := call.rip
  obtain ⟨lo, hi, frame⟩ := frame_at built found entry
  have code : s.code + im.code.size < 2^47 := call.placed.low _ List.mem_cons_self
  have low : s.instancePtr.base.toNat + 48 < 2^47 :=
    call.placed.low ⟨s.instancePtr.base.toNat, 48⟩ (by simp [Site.regions, Instance.regions])
  have align : s.instancePtr.base.toNat % 8 = 0 :=
    call.placed.aligned ⟨s.instancePtr.base.toNat, 48⟩ (by simp [Instance.regions]) (by simp)
  have stack := call.placed.call
  have top := call.rsp
  have stackLow : s.stackLow + (s.stackTop - s.stackLow) < 2^47 :=
    call.placed.low s.stack (by simp [Site.regions])
  have topEq : (x.a.gpr.get .rsp).toNat = s.stackTop-8 := by omega
  have guardRun := frame.admission X x.v x.a (s.code+off) s.budget s.returnTo
    (by simpa [pc] using rip) (by omega) (call.code.slice _ _) (by rw [call.inst]; omega)
    (by rw [call.inst]; exact align) (by rw [call.inst]; exact call.data.funds _ (.inl rfl))
    (fun _ => ⟨by omega, by omega, by simpa only [topEq] using call.saved .read (.inl rfl), call.placed.returnOK⟩)
  rw [ite_eq_left short] at guardRun
  refine guardRun.mono fun _ _ outcome => ?_
  simpa only [Budget.Outcome, ite_eq_left short] using outcome

theorem stack_failure (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (call : Ready m im (m.imports.length+i) X s args st x.a x.v)
    (fp : x.f.standard) (world : h.world st.host x.v)
    (short : s.budget.toNat < charge m im (m.imports.length+i)) :
    Runs X (callback m im X s h) (Returned m im X s h x st 4 []) [] x := by
  have run := of_reaches (host := callback m im X s h) (rejected built found call short) x.f
  refine Runs.bind (xs := []) (ys := []) run ?_
  rintro ⟨b, w, f⟩ ⟨⟨eq, df, rip, regs⟩, same⟩
  change w = x.v at eq
  change f = x.f at same
  subst w f
  change b.gpr = _ at regs
  refine .done ⟨rip, ?_, ?_, ?_, ?_, ?_, df.trans call.df, fp, ?_, call.writable, call.data,
    world, call.apart, call.code, call.frame, ?_⟩
  · have low : s.stackLow + (s.stackTop - s.stackLow) < 2^47 :=
      call.placed.low s.stack (by simp [Site.regions])
    have top : BitVec.toNat (x.a.gpr.get .rsp) + 8 = s.stackTop := call.rsp
    simp [regs, Table.get_set, BitVec.toNat_add]
    omega
  · simp [regs, Table.get_set]
  · rintro g (rfl | rfl | rfl | rfl) <;> simp [regs, Table.get_set]
  · simp [regs, Table.get_set]
  · simp [regs, Table.get_set]
  · have bound : s.vector.toNat + 8*s.count < 2^47 :=
      call.placed.low s.args (by simp [Site.regions])
    simp [VectorAt]
    omega
  · exact fun held _ _ => held

#print axioms frame_at
#print axioms rejected
#print axioms stack_failure

end LeanExe.X86.Execution
