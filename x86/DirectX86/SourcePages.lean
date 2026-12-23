module

public import DirectX86.SourceEval

@[expose] public section

namespace LeanExe.X86.Execution.Fuel
open Wasm Wasm.SmallStep

variable {α : Type} {e : Env α} {f : Frame} {st t : Store α} {l r : Locals}
  {a b : Config α} {n i k d : Nat} {op : Wasm.Instruction} {p q : Program}
  {input output ts us : List ValueType} {base vs xs : List Value} {c : Continuation α}

variable {addr off : UInt32} {mem : Mem}

theorem Env.is32 (e : Env α) : e.m.memIs64 = false := by
  unfold Module.memIs64
  split
  next d eq => exact (e.valid.memories d eq).1
  · rfl

theorem Env.good.memory (ok : e.good st) (same : mem.pages = st.mem.pages)
    (keep : ∀ i, st.mem.pages * 65536 ≤ i → mem.bytes i = st.mem.bytes i) :
    e.good {st with mem := mem} := by
  obtain ⟨shape,admits⟩ := ok
  refine ⟨⟨shape.distinct,shape.types,?_,shape.growth,?_⟩,admits⟩
  · exact same ▸ shape.limit
  · intro i lo hi
    change 65536 * mem.pages ≤ i at lo
    rw [same] at lo
    exact (keep i (by omega)).trans (shape.unused i lo hi)

theorem sum_le (addr off : UInt32) : (addr+off).toNat ≤ addr.toNat + off.toNat := by
  rw [UInt32.toNat_add]
  exact Nat.mod_le ..

theorem Env.good.write8 (ok : e.good st) (v : UInt8)
    (le : addr.toNat + off.toNat + 1 ≤ st.mem.pages * 65536) :
    e.good {st with mem := st.mem.write8 (addr+off) v} := by
  refine ok.memory rfl ?_
  intro j lo
  have hi := sum_le addr off
  simp only [Mem.write8]
  repeat' first | rfl | omega | split

theorem Env.good.write32 (ok : e.good st) (v : UInt32)
    (le : addr.toNat + off.toNat + 4 ≤ st.mem.pages * 65536) :
    e.good {st with mem := st.mem.write32 (addr+off) v} := by
  refine ok.memory rfl ?_
  intro j lo
  have hi := sum_le addr off
  simp only [Mem.write32]
  repeat' first | rfl | omega | split

theorem Env.good.write64 (ok : e.good st) (v : UInt64)
    (le : addr.toNat + off.toNat + 8 ≤ st.mem.pages * 65536) :
    e.good {st with mem := st.mem.write64 (addr+off) v} := by
  refine ok.memory rfl ?_
  intro j lo
  have hi := sum_le addr off
  simp only [Mem.write64]
  repeat' first | rfl | omega | split

theorem Env.good.grow {delta : UInt32} {prev : Nat} (ok : e.good st)
    (present : e.m.memory.isSome)
    (success : st.mem.grow delta (st.memoryCap e.m 0) = some (mem,prev)) :
    e.good {st with mem := mem} := by
  obtain ⟨shape,admits⟩ := ok
  rw [shape.growth present,Mem.grow] at success
  split at success
  next le =>
    cases success
    refine ⟨⟨shape.distinct,shape.types,le,shape.growth,?_⟩,admits⟩
    intro i lo hi
    change 65536 * (st.mem.pages + delta.toNat) ≤ i at lo
    exact shape.unused i (by omega) hi
  · contradiction

theorem Checks.memorySize : Checks e (n+1) f .memorySize [] [.i32] := by
  intro st l base p ok loc args
  have ty : hasType (sizeValue e.m.memIs64 st.mem.pages) .i32 := by rw [e.is32]; trivial
  rw [execOne.eq_def]
  exact .fall ok loc (by rw [← args.nil]; exact Stack.push ty) (.single .memorySize)

theorem Checks.memoryGrow (present : e.m.memory.isSome) :
    Checks e (n+1) f .memoryGrow [.i32] [.i32] := by
  rintro st ⟨ps,ls,vs⟩ base p ok loc args
  obtain ⟨v,eq,ty⟩ := args.one
  change vs = _ at eq
  subst vs
  obtain ⟨delta,rfl⟩ := type_i32 ty
  cases result : st.mem.grow delta (st.memoryCap e.m 0) with
  | none =>
    simp only [execOne.eq_def,result]
    exact .fall ok loc (Stack.push trivial) (.single (.memoryGrowFailure result))
  | some pair =>
    obtain ⟨mem,cur⟩ := pair
    simp only [execOne.eq_def,result]
    exact .fall (ok.grow present result) loc (Stack.push trivial)
      (.single (.memoryGrowSuccess result))

#print axioms Env.good.write64
#print axioms Checks.memoryGrow

end LeanExe.X86.Execution.Fuel
