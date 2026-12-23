module

public import DirectX86.BodyState

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot Native FrameContract FrameEntry Budget

structure Back (X : Setting) (s : Site) (P : Nat → Prop) (status : U64)
    (Q : MachineView → Prop) (a : IntRegs) (v : MachineView) (d : IntRegs)
    (z : MachineView) : Prop where
  rip : d.rip = s.returnTo
  rsp : (d.gpr.get .rsp).toNat = s.stackTop
  result : d.gpr.get .rax = status
  retained : Retains a d
  instanceSave : d.gpr.get .r12 = a.gpr.get .r12
  vectorSave : d.gpr.get .r13 = a.gpr.get .r13
  direction : d.flags.df = false
  wrote : Writes X (s.changed P) v z
  budget : word X z s.debit.base s.budget
  saved : word X z (s.stackTop-8) s.returnTo
  post : ∃ u, Q u ∧ Writes X s.debit.contains u z

variable {α : Type} {s : Site} {m : Wasm.Module} {im : Native.Image}
    {X : Setting} {size off stop idx i : Nat} {args : List Wasm.Value}
    {a b : IntRegs} {v w u : MachineView} {st : Wasm.Store α}
    {P : Nat → Prop} {fn : Wasm.Function} {status : U64} {Q : MachineView → Prop}
    {f : StackMap s size}

theorem Writes.field (h : Writes X (f.effect P) w u) (placed : Placed s m im)
    (allowed : Allowed s m P) {balance : U64} (held : Field X w f.field balance) :
    Field X u f.field balance := by
  have sep : clear (f.effect P) ⟨f.field.toNat, 8⟩ := by
    rw [f.address]
    exact allowed.budget placed
  exact ⟨held.aligned, held.low, h.keep held.read sep, h.keep held.write sep⟩

theorem Writes.restore (h : Writes X (f.effect P) w u) (placed : Placed s m im)
    (allowed : Allowed s m P) (entered : Writes X s.localByte v w)
    (code : Installed X v s im) {ws : Words} {start : Nat} {bs : List Byte}
    (bank : Cells X start bs f.sp 3 ws w)
    (lo : 21 ≤ stop) (hi : stop ≤ im.code.size) :
    Cells X (s.code+(stop-21)) ((chunk im (stop-21) 21).map UInt8.toBitVec) f.sp 3 ws u := by
  have before : s.code + im.code.size ≤ f.sp.toNat := by
    have := placed.before_stack
    have := f.bottom
    have := f.base
    omega
  have installed := (entered.weaken (fun _ e => Site.owns_local e)).installed placed code
  have final := (h.weaken (fun _ e => allowed.within e)).installed placed installed
  refine ⟨by rw [h.kernel]; exact bank.apart, ?_, bank.aligned, bank.room, final.slice _ _, ?_⟩
  · rw [chunk_length _ _ _ (by omega)]
    omega
  intro j lt k access
  apply h.keep (bank.data j lt k access)
  change clear (f.effect P) ⟨(addr f.sp j).toNat, 8⟩
  rw [bank.address lt]
  intro p mem
  apply allowed.saves p
  simp only [Region.contains, StackMap.saves] at *
  omega

theorem Writes.refund (apart : u.kernel.space.Apart) :
    Writes X s.debit.contains u (rewritten u f.field s.budget) := by
  refine Writes.of_outside (Outside.budget apart _) ?_
  intro j lo hi
  rw [f.address] at lo hi
  exact ⟨lo, hi⟩

theorem Body.invoke {steps : Nat}
    (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (entry : im.entries[m.imports.length+i]? = some off)
    (call : Ready m im (m.imports.length+i) X s args st a v)
    (enough : charge m im (m.imports.length+i) ≤ s.budget.toNat)
    (space : charge m im (m.imports.length+i) ≤ s.stackBytes)
    (allowed : Allowed s m P)
    (body : ∀ l : StackMap s (readWord im.code (off+34)),
      Body X l (s.code+(off+38)) (bodyCode im off (stopOffset im (m.imports.length+i)))
        P status Q steps v) :
    Reaches X (Back X s P status Q a v) (5 + steps + 9) a v := by
  let stop := stopOffset im (m.imports.length+i)
  obtain ⟨lo, hi, frame⟩ := frame_at built found entry
  change off + 59 ≤ stop at lo
  change stop ≤ im.code.size at hi
  let l := call.placed.layout frame space
  obtain ⟨caller, target, setup⟩ := call.entry l entry (by omega)
  refine (frame.admitted call.policy enough setup).bind ?_
  rintro b w ⟨entered, df, paid, cells⟩
  obtain ⟨ws, live⟩ := Live.start call.toPrepared lo hi entered df
  refine (body l ws b w live).bind ?_
  intro c u out
  have last := out.wrote.restore call.placed allowed live.wrote call.code cells (by omega : 21 ≤ stop) hi
  have funds := out.wrote.field call.placed allowed paid
  have next : c.rip = pc (s.code+(stop-21)) 0 := by
    rw [out.rip]
    change pc _ (bodyCode im off stop).length = _
    rw [bodyCode, chunk_length _ _ _ (by omega)]
    unfold pc
    congr 1
    omega
  have bound := call.placed.before_instance
  have pointer := l.address
  have toCaller := frame.finish (a := c) call.policy setup.rsp setup.room
    (by rw [target]; exact call.placed.returnOK) next (out.rsp.trans l.alloc.symm)
    (by rw [out.instanceReg]; exact l.pointer) (by omega) setup.separate last funds
  refine toCaller.mono ?_
  rintro d z ⟨rfl, money, ret, direction, regs⟩
  have refund := Writes.refund (f := l) (X := X) last.apart
  have keep := Retains.allocate entered.2.2
  refine ⟨ret.trans target, ?_, ?_, (keep.trans out.retained).restore regs,
    ?_, ?_, direction.trans out.df, ?_, ?_, ?_, u, out.post, refund⟩
  · have top : BitVec.toNat (a.gpr.get .rsp) + 8 = s.stackTop := call.rsp
    have := call.placed.top
    simp [regs, returned, Table.get_set, BitVec.toNat_add]
    omega
  · simp [regs, returned, Table.get_set, out.result]
  · simp [regs, returned, Table.get_set]
  · simp [regs, returned, Table.get_set]
  · refine (live.wrote.weaken (fun _ h => .inl h)).trans
      ((out.wrote.weaken ?_).trans (refund.weaken (fun _ h => .inl (.inr h))))
    rintro j (scratch | other)
    · exact .inl (.inl (l.inner scratch))
    · exact .inr other
  · change word _ _ (s.instancePtr.base.toNat + 32) _
    rw [← pointer]
    rintro k (rfl | rfl)
    · exact money.read
    · exact money.write
  · have := l.top
    have := l.bottom
    have := l.base
    have atTop : word X u (addr l.sp 2).toNat (caller 2).toBitVec := last.data 2 (by decide)
    rw [last.address (by decide : 2 < 3), show l.sp.toNat + 8*2 = s.stackTop-8 by omega, target] at atTop
    apply refund.word atTop
    intro j hit
    apply call.placed.stack_debit.exclude
    simp only [Region.contains, Site.stack] at *
    omega

theorem Back.after {x y : Machine} {h : Host α} {code : UInt32} {values : List Wasm.Value}
    {final : Wasm.Store α} (ready : Ready m im idx X s args st x.a x.v)
    (start : Start m im X s h idx st args x)
    (stable : h.stable X) (allowed : Allowed s m P) (same : final.host = st.host)
    (back : Back X s P status Q x.a x.v y.a y.v) (fp : y.f = x.f)
    (result : status.setWidth 32 = code.toBitVec)
    (data : Data m X s.instancePtr final y.v s.budget)
    (out : VectorAt X y.v s.vector values) : Returned m im X s h x final code values y := by
  have owned : Writes X (s.owned m) x.v y.v := by
    apply back.wrote.weaken
    rintro j (loc | other)
    · exact Site.owns_local loc
    · exact allowed.inside _ other
  refine ⟨back.rip, back.rsp, by rw [back.result]; exact result, back.retained,
    back.instanceSave, back.vectorSave, back.direction, fp.symm ▸ start.2.1, out, ?_,
    data, ?_, by rw [owned.kernel]; exact ready.apart, owned.installed ready.placed ready.code,
    ?_, owned.kept⟩
  · intro j lt
    obtain ⟨_, old⟩ := ready.writable j lt
    exact old.refresh owned.kernel
  · rw [same]
    refine owned.world start.2.2.1 stable ?_
    rintro j ⟨r, mem, inside⟩
    exact start.2.2.2.2 r (List.mem_cons_of_mem _ mem) j inside.1 inside.2
  · intro j lt
    obtain ⟨_, old⟩ := ready.frame j lt
    exact old.refresh owned.kernel

#print axioms Back.after
#print axioms Body.invoke

end LeanExe.X86.Execution
