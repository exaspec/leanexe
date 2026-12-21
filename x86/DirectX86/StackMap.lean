module

public import DirectX86.Regions

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot Native FrameContract

structure StackMap (s : Site) (size : Nat) where
  sp : U64
  bp : U64
  field : U64
  top : sp.toNat + 24 = s.stackTop
  base : bp.toNat + size = sp.toNat
  bottom : s.stackLow ≤ bp.toNat
  address : field.toNat = s.instancePtr.base.toNat + 32
  alloc : sp - Bits.ofNat 64 size = bp
  pointer : s.instancePtr.base + 32 = field
  aligned : bp.toNat % 8 = 0

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {a : IntRegs} {v : MachineView} {args : List Wasm.Value} {st : Wasm.Store α}
    {idx off size : Nat} {fn : Wasm.Function}

def Placed.layout {extra debit : Nat} {guardBytes reserve restore : List UInt8}
    (h : Placed s m im) (frame : FrameContract fn extra size debit guardBytes reserve restore)
    (room : debit ≤ s.stackBytes) : StackMap s size := by
  unfold Site.stackBytes at room
  have limit := h.room
  have top := h.top
  have align := h.call
  have charge := frame.accounts
  have sz := frame.alignment
  have inst := h.instance_low
  let sp := Bits.ofNat 64 (s.stackTop-24)
  let bp := Bits.ofNat 64 (s.stackTop-24-size)
  have eq : sp.toNat = s.stackTop-24 := Nat.mod_eq_of_lt (by omega : s.stackTop-24 < 2^64)
  have eb : bp.toNat = s.stackTop-24-size := Nat.mod_eq_of_lt (by omega : s.stackTop-24-size < 2^64)
  refine ⟨sp, bp, s.instancePtr.base + 32, by omega, by omega, by omega, ?_, ?_, rfl, by omega⟩
  · change BitVec.toNat s.instancePtr.base + 48 < 2^47 at inst
    simp [Bits.toNat, BitVec.toNat_add]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      change Bits.toNat (Bits.ofNat 64 size) ≤ sp.toNat
      exact Nat.le_trans (Nat.mod_le _ _) (by omega))]
    change sp.toNat - size % 2^64 = bp.toNat
    omega

theorem StackMap.separate (f : StackMap s size) (h : Placed s m im) :
    f.field.toNat + 8 ≤ f.sp.toNat ∨ f.sp.toNat + 8*3 ≤ f.field.toNat := by
  have apart := h.stack (r := s.context) (by simp)
  have := h.room
  have := f.top
  have := f.base
  have := f.bottom
  have := f.address
  simp only [Region.apart, Site.stack, Site.context] at apart
  omega

theorem StackMap.rsp (f : StackMap s size) (h : Placed s m im)
    (eq : (a.gpr.get .rsp).toNat + 8 = s.stackTop) : a.gpr.get .rsp = f.sp + 16 := by
  have := h.top
  have := f.top
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  change (a.gpr.get .rsp).toNat = (f.sp.toNat + 16) % 2^64
  omega

theorem chunk_length (im : Native.Image) (pos len : Nat) (fit : pos + len ≤ im.code.size) :
    ((chunk im pos len).map UInt8.toBitVec).length = len := by
  simp only [chunk, List.length_map, List.length_take, List.length_drop, Array.length_toList]
  change min len (im.code.size-pos) = len
  omega

theorem Placed.stack_cells (place : Placed s m im)
    (apart : v.kernel.space.Apart)
    (frame : ∀ i, s.stackLow + 8*(i+1) ≤ s.stackTop → ∃ x, word X v (s.stackLow + 8*i) x)
    {start : Nat} {text : List Byte} (code : PointsTo v.kernel.space X.footprint v.mem .execute start text)
    (base : U64) (n : Nat) (lo : s.stackLow ≤ base.toNat) (hi : base.toNat + 8*n ≤ s.stackTop)
    (aligned : base.toNat % 8 = 0) (before : start + text.length ≤ base.toNat) :
    ∃ ws, Cells X start text base n ws v := by
  have defined : ∀ i, ∃ x, i < n → word X v (base.toNat + 8*i) x := by
    intro i
    by_cases lt : i < n
    · let j := (base.toNat - s.stackLow) / 8 + i
      have al := place.floor
      have eq : s.stackLow + 8*j = base.toNat + 8*i := by dsimp [j]; omega
      obtain ⟨x, hx⟩ := frame j (by omega)
      exact ⟨x, fun _ => eq ▸ hx⟩
    · exact ⟨0, fun l => (lt l).elim⟩
  have all := Classical.axiomOfChoice defined
  obtain ⟨xs, slots⟩ := all
  have top := place.top
  refine ⟨fun i => UInt64.ofBitVec (xs i),apart,before,aligned,by omega,code,?_⟩
  intro i lt k access
  have eq : (addr base i).toNat = base.toNat + 8*i := by
    change BitVec.toNat base + 8*n ≤ s.stackTop at hi
    simp [addr, disp, Bits.ofNat, Bits.toNat, BitVec.toNat_add]
    omega
  rw [eq]
  exact slots i lt k access

theorem Prepared.stack_cells (call : Prepared m im idx X s args st a v)
    (base : U64) (n pos len : Nat)
    (lo : s.stackLow ≤ base.toNat) (hi : base.toNat + 8*n ≤ s.stackTop)
    (aligned : base.toNat % 8 = 0) (fit : pos + len ≤ im.code.size) :
    ∃ ws, Cells X (s.code+pos) ((chunk im pos len).map UInt8.toBitVec) base n ws v := by
  refine call.placed.stack_cells call.apart call.frame (call.code.slice pos len) base n lo hi aligned ?_
  rw [chunk_length _ _ _ fit]
  have := call.placed.before_stack
  omega

theorem Prepared.field (call : Prepared m im idx X s args st a v) (f : StackMap s size) :
    Budget.Field X v f.field s.budget := by
  have := call.placed.instance_low
  have := call.placed.instance_align
  have := f.address
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [f.address]; exact call.data.funds _ (.inl rfl)
  · rw [f.address]; exact call.data.funds _ (.inr rfl)

theorem Ready.entry (call : Ready m im idx X s args st a v)
    (f : StackMap s size) (entry : im.entries[idx]? = some off)
    (fit : off + 38 ≤ im.code.size) :
    ∃ ws, (ws 2).toBitVec = s.returnTo ∧
      Entry X v a (s.code+off) 3 f.sp f.field s.budget ws
        (chunk im off 17) (chunk im (off+17) 21) := by
  have top := f.top
  have base := f.base
  have low := f.bottom
  have align := call.placed.call
  obtain ⟨ws, cells⟩ := call.stack_cells f.sp 3 (off+17) 21
    (by omega) (by omega) (by omega) (by omega)
  have last : word X v (addr f.sp 2).toNat (ws 2).toBitVec := cells.data 2 (by decide)
  rw [cells.address (by decide : 2 < 3), show f.sp.toNat + 8*2 = s.stackTop-8 by omega] at last
  have ptr := f.address
  have before := call.placed.before_instance
  obtain ⟨j, pos, rip⟩ := call.rip
  have eq := Option.some.inj (pos.symm.trans entry)
  subst j
  refine ⟨ws, word.unique last call.saved, ?_, f.rsp call.placed call.rsp, ?_,
    by rw [call.inst]; exact f.pointer, by omega, f.separate call.placed, by decide,
    call.code.slice off 17, ?_, call.field f⟩
  · simpa [pc] using rip
  · rw [call.inst]; have := call.placed.instance_low; omega
  · rw [Nat.add_assoc]; exact cells

theorem StackMap.liveWrites (f : StackMap s size) (h : Placed s m im)
    (apart : v.kernel.space.Apart) (a : IntRegs) (charge : Nat) :
    Writes X s.localByte v (activeView v a f.sp f.field s.budget charge) := by
  have debit := Outside.budget (X := X) (p := f.field) apart
    (s.budget - Bits.ofNat 64 charge)
  have top := f.top
  have base := f.base
  have low := f.bottom
  have lim := h.top
  refine Writes.trans (Writes.of_outside debit ?_) (Writes.of_outside
    (Outside.saves (sp := f.sp) a (by rw [debit.kernel]; exact apart) (by omega)) ?_)
  · intro i l u
    right
    have := f.address
    simp only [Region.contains, Site.debit]
    omega
  · intro i l u
    left
    simp only [Region.contains, Site.stack]
    omega

#print axioms Ready.entry
#print axioms StackMap.liveWrites
#print axioms Placed.layout
#print axioms Prepared.stack_cells

end LeanExe.X86.Execution
