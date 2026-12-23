module

public import DirectX86.ControlCallee

/-! The running caller keeps its input vector, stack pointer, budget,
and protected registers across each interval and successive CALLs. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Loop

structure Context (X : Setting) (a : IntRegs) (start n : Nat) (text : List Byte)
    (bp low p : U64) : Prop where
  stack : start+text.length ≤ low.toNat
  codeField : start+text.length ≤ p.toNat
  depth : low.toNat ≤ bp.toNat
  apart : p.toNat+8 ≤ bp.toNat ∨ bp.toNat+8*n ≤ p.toNat
  inst : (a.gpr.get .r12).toNat + 40 ≤ 2^47
  ptr : a.gpr.get .r12 + 32 = p
  policy : Budget.restartSafe X.config

structure Active (X : Setting) (a : IntRegs) (v : MachineView)
    (start n : Nat) (text : List Byte) (bp low p balance : U64)
    (ws : Words) (off : Nat) (b : IntRegs) (w : MachineView) : Prop where
  here : At X start text bp n ws off b w
  ctx : b.gpr.get .r12 = a.gpr.get .r12
  dst : b.gpr.get .r13 = a.gpr.get .r13
  regs : Retains a b
  writes : NestedMemory X low (bp.toNat + 8*n) p v w
  field : Budget.Field X w p balance

variable {X : Setting} {a b : IntRegs} {v w : MachineView} {base entry arity k start n off : Nat}
    {text : List Byte} {bp low p balance : U64} {ws : Words}

theorem Active.chunk {us : Words} {last : Nat}
    (atB : Active X a v start n text bp low p balance ws off b w)
    (ct : Context X a start n text bp low p)
    (run : At X start text bp n ws off b w →
      Path X (Arrived X start text bp n us last b w) b w) :
    Path X (Active X a v start n text bp low p balance us last) b w := by
  refine (run atB.here).bind ?_
  rintro c t ⟨pc, regs, writes⟩
  exact .done ⟨pc, (regs .r12 (by decide) (by decide)).trans atB.ctx,
    (regs .r13 (by decide) (by decide)).trans atB.dst, atB.regs.trans regs.retains,
    atB.writes.post writes ct.depth (Nat.le_refl _), writes.field atB.field ct.apart⟩

theorem Active.advance {us : Words} {bytes : List UInt8} {steps : Nat}
    (atB : Active X a v start n text bp low p balance ws off b w)
    (ct : Context X a start n text bp low p)
    (run : Interval n ws us bytes steps) (ok : sliceOK text off bytes = true) :
    Path X (Active X a v start n text bp low p balance us (off+bytes.length)) b w := by
  exact atB.chunk ct (inside run ok)

theorem Active.invokeWith {lim : Depth} {im : Image} {m : Wasm.Module} {e : Disk} {pos idx slot : Nat}
    {y : UInt64} {body : List UInt8} {prog : Wasm.Program}
    (atB : Active X a v (base+entry+38) n (Copy.window arity body k) bp low p balance ws off b w)
    (ct : Context X a (base+entry+38) n (Copy.window arity body k) bp low p)
    (bound : base+entry+exitAt arity body < 2^47)
    (reserve : Available m im e pos X v base bp low p balance prog lim) (live : lim.live)
    (mem : .call idx ∈ prog) (child : DirectTarget m im idx)
    (fit : slot+max child.fn.numParams 1 ≤ n)
    (site : siteOK (Copy.window arity body k) (entry+38) off child.target slot (entry+exitAt arity body) = true)
    (correct : WindowRun m im e pos child.j child.fn child.target slot ws y lim.child) :
    Path X (Active X a v (base+entry+38) n (Copy.window arity body k) bp low p balance
      (put ws slot y) (off+24)) b w := by
  obtain ⟨j, rfl, fn, lookup, target, dest⟩ := child
  obtain ⟨r, initial, booked⟩ := reserve
  have now : Backed r m im e pos X w base low p :=
    booked.refresh atB.writes.kernel fun text safe apart =>
      atB.writes.keep text (.inl safe) (.inl apart)
  obtain ⟨paid, cover, sp, frame, bottom, _, _, tmp, depth, live, fresh, adjacent, field, more⟩ :=
    now _ _ _ _ (initial _ mem live) target dest fn (by simpa using lookup)
  have space : 0 < max fn.numParams 1 := by omega
  have ctx : CallerFrame X b w (base+entry+38) n slot (max fn.numParams 1) (Copy.window arity body k)
      ws p low := by
    refine ⟨?_, fit, space, ct.stack, ct.codeField, ?_⟩ <;> rw [atB.here.2.1]
    · exact atB.here.2.2
    · exact ct.apart
  have outer : CallerFrame X b w (base+entry+38) n slot (max fn.numParams 1) (Copy.window arity body k)
      ws p frame :=
    ⟨ctx.old, fit, space, ctx.text.trans (by omega), ctx.field, ctx.disjoint⟩
  have prep := live.prepareCall atB.here.2.1 (by rw [atB.ctx]; exact ct.inst)
    (by rw [atB.ctx]; exact ct.ptr) atB.field outer
  let len := (im.entries[m.imports.length+j+1]?.getD im.code.size)-target
  have temp : Temporaries e (pos+target) len (extraWords m (m.imports.length+j) fn) X w
      (base+target) (max fn.numParams 1) sp frame p (addr (b.gpr.get .rsp) slot) bottom tmp := by
    refine ⟨fresh, adjacent, field, .inr ?_⟩
    rw [ctx.old.address (i := slot) (by omega), atB.here.2.1, live.top]
    omega
  have loc := atB.here
  rw [Nat.add_assoc base entry 38] at loc
  obtain ⟨extent, window⟩ := siteWindow site loc (by omega)
  have room : base+(entry+38+off)+24 ≤ base+entry+38+(Copy.window arity body k).length := by omega
  have deeper : im.verifyCall m j fn ≠ true → Available m im e pos X w base frame low p
      (balance - Bits.ofNat 64 (readWord im.code (target+1))) (fn.body ++ sites fn) lim.child := by
    intro other
    exact ⟨r, more (by simpa using other), now⟩
  refine (correct window prep temp room ctx depth cover deeper ct.policy paid).bind ?_
  rintro c u ⟨ret, cells⟩
  have under : low.toNat ≤ (b.gpr.get .rsp).toNat := by
    rw [atB.here.2.1]
    exact ct.depth
  have touch := ret.nested ctx.old (by omega) under
  rw [atB.here.2.1] at touch
  obtain ⟨ip, rsp, ctx', dst, regs, _, _, _, field, _⟩ := ret
  rw [returnPC, ← Nat.add_assoc] at ip
  rw [rsp, atB.here.2.1] at cells
  refine .done ⟨⟨ip, rsp.trans atB.here.2.1, cells⟩, ctx'.trans atB.ctx, dst.trans atB.dst,
    atB.regs.trans regs, ?_, field⟩
  refine ⟨touch.kernel.trans atB.writes.kernel, touch.trace.trans atB.writes.trace, ?_⟩
  intro kind l bs held area apart
  exact touch.keep (atB.writes.keep held area apart) (by omega) apart

theorem Active.invoke {lim : Depth} {im : Image} {m : Wasm.Module} {e : Disk} {pos idx slot : Nat}
    {y : UInt64} {body : List UInt8} {prog : Wasm.Program}
    (atB : Active X a v (base+entry+38) n (Copy.window arity body k) bp low p balance ws off b w)
    (ct : Context X a (base+entry+38) n (Copy.window arity body k) bp low p)
    (bound : base+entry+exitAt arity body < 2^47)
    (reserve : Available m im e pos X v base bp low p balance prog lim) (live : lim.live)
    (mem : .call idx ∈ prog) (child : DirectTarget m im idx)
    (correct : Usable m im e pos child.j child.fn lim.child)
    (fit : slot+max child.fn.numParams 1 ≤ n)
    (site : siteOK (Copy.window arity body k) (entry+38) off child.target slot (entry+exitAt arity body) = true)
    (word : Yields m idx child.fn.numParams (fromSlot ws slot) y lim.child) :
    Path X (Active X a v (base+entry+38) n (Copy.window arity body k) bp low p balance
      (put ws slot y) (off+24)) b w := by
  obtain ⟨j, rfl, fn, lookup, target, dest⟩ := child
  exact atB.invokeWith ct bound reserve live mem ⟨j, rfl, fn, lookup, target, dest⟩ fit site
    (correct.window lookup dest word)

#print axioms Active.invokeWith
#print axioms Active.advance
#print axioms Active.invoke

end LeanExe.X86.Native.Control
