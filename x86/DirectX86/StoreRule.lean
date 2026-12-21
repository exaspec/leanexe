module

public import DirectX86.WriteHeap
public import DirectX86.MemoryRange

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {width : UInt8} {off addr : UInt32}

def StoreStep (c : Context e X) (op : Wasm.Instruction) (width : UInt8) (off : UInt32) :=
  ∀ (st : Store α) params locals vs (addr : UInt32) (val : Value), e.good st →
    hasType val (memoryType width) →
    let l : Locals := ⟨params,locals,val::.i32 addr::vs⟩
    (addr.toNat+off.toNat+width.toNat > st.mem.pages*65536 →
      Fails c op st l .outOfBoundsMemory) ∧
    (addr.toNat+off.toNat+width.toNat ≤ st.mem.pages*65536 →
      ∃ mem, Advances c op st l {st with mem} ⟨params,locals,vs⟩ ∧
        mem.pages = st.mem.pages ∧ Shape e.m {st with mem} ∧
        ((addr+off).toNat + width.toNat ≤ 65536 * capacity e.m →
          Written X e.m c.site st.mem mem (addr+off) width (bits val)))

theorem Handles.store (ok : ScalarWidth width)
    (which : ∀ base ts, (plain e.m c.view.frame base ts op : Build Stack) =
      Native.memoryOp e.m c.view.frame base ts off width true)
    (src : StoreStep c op width off) : Handles c op := by
  rintro base ts rs a b st ⟨params,locals,vs⟩ ws y seen _ start
  rw [which] at seen
  obtain ⟨_,rfl,level,rfl,access⟩ := seen.memory
  have fit : Fits _ _ (memoryType width::.i32::rs) vs := start.fit
  cases fit with
  | @cons _ _ val rest input fit =>
    cases fit with
    | @cons _ _ v rest enc fit =>
      obtain ⟨addr,rfl⟩ := Fuel.type_i32 (encodes_type enc)
      have machine := start.here.access access rfl c.room c.exits ok (addr := addr) enc.word.symm
      have good : e.good st := ⟨start.here.1.data.toShape,start.here.1.admits⟩
      obtain ⟨bad,store⟩ := src st params locals rest addr val good (encodes_type input)
      split at machine
      next fail => exact .trap (bad fail) rfl machine
      next inside =>
        obtain ⟨mem,step,pages,shape,effect⟩ := store (Nat.le_of_not_gt inside)
        refine .next step level (machine.thenDo ?_)
        rintro z ⟨_,move,here,sum,ptr⟩
        have bound : (addr+off).toNat+width.toNat ≤ 65536*capacity e.m := by
          have := good.1.limit
          omega
        refine Quiet.mono (here.writeHeap move rfl c.room ok ptr bound ?_ pages shape (effect bound)) ?_
        · simpa [List.length_cons, Nat.add_assoc] using input.word.symm
        · exact fun _ hit => ⟨_,fun _ _ => rfl,hit,⟨start.vars.types,start.vars.read⟩,fit⟩

theorem Handles.store8 (off : UInt32) : Handles c (.store8 off) := by
  refine Handles.store (width := 1) (off := off) (.inl rfl) (fun _ _ => rfl) ?_
  intro st params locals vs addr val ok ty
  obtain ⟨v,rfl⟩ := Fuel.type_i32 ty
  refine ⟨fun bad _ _ _ => .store8Trap bad,fun good => ?_⟩
  refine ⟨st.mem.write8 (addr+off) v.toUInt8,fun _ _ _ => .store8 good,rfl,
    (ok.write8 v.toUInt8 good).1,?_⟩
  intro bound _ heap apart
  have low : v.toUInt64.toBitVec.setWidth 8 = v.toUInt8.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  change Heap _ (putBytes _ _ (Bits.toBytes (v.toUInt64.toBitVec.setWidth 8))) _ _ _
  rw [low]
  exact heap.write8 apart bound v.toUInt8

theorem Handles.store32 (off : UInt32) : Handles c (.store32 off) := by
  refine Handles.store (width := 4) (off := off) (.inr (.inl rfl)) (fun _ _ => rfl) ?_
  intro st params locals vs addr val ok ty
  obtain ⟨v,rfl⟩ := Fuel.type_i32 ty
  refine ⟨fun bad _ _ _ => .store32Trap bad,fun good => ?_⟩
  refine ⟨st.mem.write32 (addr+off) v,fun _ _ _ => .store32 good,rfl,
    (ok.write32 v good).1,?_⟩
  intro bound _ heap apart
  have low : v.toUInt64.toBitVec.setWidth 32 = v.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  change Heap _ (putBytes _ _ (Bits.toBytes (v.toUInt64.toBitVec.setWidth 32))) _ _ _
  rw [low]
  exact heap.write32 apart bound v

theorem Handles.store64 (off : UInt32) : Handles c (.store64 off) := by
  refine Handles.store (width := 8) (off := off) (.inr (.inr rfl)) (fun _ _ => rfl) ?_
  intro st params locals vs addr val ok ty
  obtain ⟨v,rfl⟩ := Fuel.type_i64 ty
  refine ⟨fun bad _ _ _ => .store64Trap rfl bad,fun good => ?_⟩
  refine ⟨st.mem.write64 (addr+off) v,fun _ _ _ => .store64 rfl good,rfl,
    (ok.write64 v good).1,?_⟩
  exact fun bound _ heap apart => heap.write64 apart bound v

#print axioms Handles.store8
#print axioms Handles.store32
#print axioms Handles.store64

end LeanExe.X86.Execution.Sim
