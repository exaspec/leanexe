module

public import DirectX86.DataWrite
public import DirectX86.SourceGlobal
public import DirectX86.ResultWords

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native Native.Interval

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}
  {z : Machine} {value : UInt64} {view : View} {first last : Builder}

open Wasm

theorem Site.inTable (lt : i < m.globals.length)
    (lo : s.instancePtr.globals.toNat+8*i ≤ j) (hi : j < s.instancePtr.globals.toNat+8*i+8) :
    (s.globals m).contains j := by
  simp only [Site.globals,Region.contains]
  omega

theorem Data.setGlobal {balance new : U64} {val : Value}
    (data : Data m X s.instancePtr st v balance) (place : Placed s m im)
    (writes : Writes X (Region.contains ⟨s.instancePtr.globals.toNat+8*i,8⟩) v w)
    (lt : i < m.globals.length)
    (shape : Shape m (Fuel.replace st i val))
    (rep : Represents new val)
    (cell : word X w (s.instancePtr.globals.toNat+8*i) new) :
    Data m X s.instancePtr (Fuel.replace st i val) w balance := by
  refine data.change writes ?_ shape rfl ?_ (data.keepHeap writes ?_)
  · intro j header hit
    exact (place.context (r := s.globals m) (by simp)).exclude header
      (Site.inTable lt hit.1 hit.2)
  · intro j x read
    change (st.globals.globals.set i val)[j]? = some x at read
    by_cases eq : j = i
    · subst j
      have limit : i < st.globals.globals.length := data.toShape.length.symm ▸ lt
      simp only [List.getElem?_set_self limit,Option.some.injEq] at read
      subst x
      exact ⟨_,rep,cell⟩
    · rw [List.getElem?_set_ne (Ne.symm eq)] at read
      obtain ⟨_,value,held⟩ := data.global _ _ read
      refine ⟨_,value,writes.word held ?_⟩
      intro k atJ atI
      simp only [Region.contains] at atJ atI
      omega
  · intro j heap hit
    exact place.heap.exclude (Site.inTable lt hit.1 hit.2) heap

#print axioms Data.setGlobal

end LeanExe.X86.Execution
