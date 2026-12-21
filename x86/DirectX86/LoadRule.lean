module

public import DirectX86.ReadHeap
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

def LoadStep (c : Context e X) (op : Wasm.Instruction) (width : UInt8) (off : UInt32) :=
  ∀ (st : Store α) params locals vs (addr : UInt32),
    let l : Locals := ⟨params,locals,.i32 addr::vs⟩
    (addr.toNat+off.toNat+width.toNat > st.mem.pages*65536 →
      Fails c op st l .outOfBoundsMemory) ∧
    (addr.toNat+off.toNat+width.toNat ≤ st.mem.pages*65536 →
      ∃ val u, ∃ data : Bits (8*width.toNat),
        Advances c op st l st ⟨params,locals,val::vs⟩ ∧
        Encodes (memoryType width) u val ∧ data.setWidth 64 = u.toBitVec ∧
        data.toBytes = Execution.raw (st.mem.readBytes (addr+off).toNat width.toNat))

theorem Handles.load (ok : ScalarWidth width)
    (which : ∀ base ts, (plain e.m c.view.frame base ts op : Build Stack) =
      Native.memoryOp e.m c.view.frame base ts off width false)
    (src : LoadStep c op width off) : Handles c op := by
  rintro base ts rs a b st ⟨params,locals,vs⟩ ws y seen _ start
  rw [which] at seen
  obtain ⟨tail,rfl,level,rfl,access⟩ := seen.memory
  have fit : Fits _ _ (.i32::tail) vs := start.fit
  cases fit with
  | @cons _ _ v rest enc fit =>
    obtain ⟨addr,rfl⟩ := Fuel.type_i32 (encodes_type enc)
    have machine := start.here.access access rfl c.room c.exits ok (addr := addr) enc.word.symm
    obtain ⟨bad,good⟩ := src st params locals rest addr
    split at machine
    next fail => exact .trap (bad fail) rfl machine
    next inside =>
      have le := Nat.le_of_not_gt inside
      obtain ⟨val,u,data,step,value,reg,eq⟩ := good le
      refine Progress.write start.vars fit level step value (machine.thenDo ?_)
      rintro z ⟨_,move,here,sum,ptr⟩
      have bound : (addr+off).toNat+width.toNat ≤ 65536*capacity e.m := by
        have := here.1.data.limit
        omega
      have heap : Heap X z.v c.site.instancePtr.heap.toNat (65536*capacity e.m) st.mem :=
        here.1.data.bytes
      exact here.readHeap move rfl c.room ok ptr bound (eq.symm ▸ heap.read bound) reg

theorem Handles.load8U (off : UInt32) : Handles c (.load8U off) := by
  refine Handles.load (width := 1) (off := off) (.inl rfl) (fun _ _ => rfl) ?_
  intro st params locals vs addr
  refine ⟨fun bad _ _ _ => .load8UTrap bad,fun good => ?_⟩
  let b := st.mem.read8 (addr+off)
  refine ⟨.i32 b.toUInt32,_,b.toBitVec,fun _ _ _ => .load8U good,.i32 _,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp
  · exact byte_eq b

theorem Handles.load32 (off : UInt32) : Handles c (.load32 off) := by
  refine Handles.load (width := 4) (off := off) (.inr (.inl rfl)) (fun _ _ => rfl) ?_
  intro st params locals vs addr
  refine ⟨fun bad _ _ _ => .load32Trap bad,fun good => ?_⟩
  let v := st.mem.read32 (addr+off)
  refine ⟨.i32 v,_,v.toBitVec,fun _ _ _ => .load32 good,.i32 _,?_,read32_eq _ _⟩
  apply BitVec.eq_of_toNat_eq
  simp

theorem Handles.load64 (off : UInt32) : Handles c (.load64 off) := by
  refine Handles.load (width := 8) (off := off) (.inr (.inr rfl)) (fun _ _ => rfl) ?_
  intro st params locals vs addr
  refine ⟨fun bad _ _ _ => .load64Trap rfl bad,fun good => ?_⟩
  let v := st.mem.read64 (addr+off)
  exact ⟨.i64 v,_,v.toBitVec,fun _ _ _ => .load64 rfl good,.i64 _,rfl,read64_eq _ _⟩

#print axioms Handles.load8U
#print axioms Handles.load32
#print axioms Handles.load64

end LeanExe.X86.Execution.Sim
