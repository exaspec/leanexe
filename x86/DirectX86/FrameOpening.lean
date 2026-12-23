module

public import DirectX86.Allocation

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

theorem Writes.arguments (writes : Writes X s.localByte v w) (place : Placed s m im)
    (held : VectorAt X v s.vector args) (fit : args.length ≤ s.count) :
    VectorAt X w s.vector args := by
  refine ⟨held.1,?_⟩
  intro i arg found
  obtain ⟨value,rep,read⟩ := held.2 i arg found
  have := (List.getElem?_eq_some_iff.mp found).1
  refine ⟨value,rep,writes.keep read ?_⟩
  change clear s.localByte ⟨s.vector.toNat+8*i,8⟩
  intro j mem
  have inArgs : s.args.contains j := by
    simp only [Site.args, Region.contains] at *
    omega
  rintro (stack | money)
  · exact (place.stack (by simp)).exclude stack inArgs
  · exact (place.args (by simp)).exclude inArgs (Site.in_context money)

theorem Budget.Field.fundsAt {r val : U64} (paid : Budget.Field X v r val)
    (atField : r.toNat = s.instancePtr.base.toNat + 32) : word X v s.debit.base val := by
  change word _ _ (s.instancePtr.base.toNat + 32) _
  rw [← atField]
  rintro k (rfl | rfl)
  · exact paid.read
  · exact paid.write

theorem opening (built : compile m = .ok im) (found : m.funcs[i]? = some fn)
    (entry : im.entries[m.imports.length+i]? = some off)
    (call : Ready m im (m.imports.length+i) X s args st x.a x.v)
    (start : Start m im X s h (m.imports.length+i) st args x)
    (stable : h.stable X) (enough : charge m im (m.imports.length+i) ≤ s.budget.toNat)
    (space : charge m im (m.imports.length+i) ≤ s.stackBytes) :
    ∃ F : Allocation m im X s h x (readWord im.code (off+34)) (charge m im (m.imports.length+i))
        (stopOffset im (m.imports.length+i)),
      Reaches X (fun b w => ∃ ws, InFrame F st ws (off+38) ⟨b,w,x.f⟩ ∧
        b.gpr.get .rsi = s.vector ∧ VectorAt X w s.vector args) 9 x.a x.v := by
  let stop := stopOffset im (m.imports.length+i)
  obtain ⟨lo,hi,frame⟩ := frame_at built found entry
  change off+59 ≤ stop at lo
  change stop ≤ im.code.size at hi
  let l := call.placed.layout frame space
  obtain ⟨caller,target,setup⟩ := call.entry l entry (by omega)
  let alloc : Allocation m im X s h x (readWord im.code (off+34))
      (charge m im (m.imports.length+i)) stop :=
    ⟨l,caller,target,call.rsp,call.placed,call.policy,call.cpu,stable,start.2.2.2.2,
      by omega,hi,enough,space,_,_,_,_,frame⟩
  refine ⟨alloc, (frame.admitted call.policy enough setup).mono ?_⟩
  rintro b w ⟨entered,df,paid,cells⟩
  obtain ⟨ws,live⟩ := Live.start call.toPrepared lo hi entered df
  have owned : Writes X (s.owned m) x.v w := live.wrote.weaken fun _ e => Site.owns_local e
  have code := owned.installed call.placed call.code
  have back : Backing alloc w := by
    refine ⟨cells.apart,code,owned.kept,?_,?_,?_⟩
    · intro j lt
      obtain ⟨_,old⟩ := call.frame j lt
      exact old.refresh owned.kernel
    · intro j lt
      obtain ⟨_,old⟩ := call.writable j lt
      exact old.refresh owned.kernel
    · intro j lt
      have wordAt : word X w (addr l.sp j).toNat (saved x.a caller j).toBitVec := cells.data j lt
      rw [cells.address lt] at wordAt
      exact wordAt
  obtain ⟨_,_,typedArgs,fits⟩ := call.fits
  have lim : args.length ≤ s.count := by rw [typed.length typedArgs]; omega
  obtain ⟨rip,rsp,body⟩ := live.atPC
  refine ⟨ws,⟨⟨back, ?_, owned.preserves stable start.2.2.2.2 start.2.2.1,
    start.2.2.2.1, ?_,rsp,live.instanceReg,live.vectorReg,Retains.allocate entered.2.2,
    live.df,start.2.1⟩,?_⟩,live.sourceReg,live.wrote.arguments call.placed call.params lim⟩
  · exact call.data.transfer call.placed (live.wrote.weaken fun _ e => .inl e)
      (Budget.Field.fundsAt paid l.address)
  · refine ⟨cells.apart,?_,body.aligned,body.room,code,body.data⟩
    have := call.placed.before_stack
    have bot := l.bottom
    change _ ≤ l.bp.toNat
    simp only [Interval.text, List.length_map, Array.length_toList]
    exact Nat.le_trans this bot
  · simpa only [pc, Nat.add_zero] using rip

#print axioms opening

end LeanExe.X86.Execution
