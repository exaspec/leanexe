module

public import DirectX86.Allocation

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

def Region.inside (a b : Region) := b.base ≤ a.base ∧ a.base+a.size ≤ b.base+b.size

variable {r d f : Region} {child : Site}

theorem Region.inside.refl : r.inside r := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem Region.inside.mem (sub : r.inside d) (hit : r.contains i) : d.contains i := by
  simp only [Region.inside,Region.contains] at *
  omega

theorem Region.inside.nonempty (sub : r.inside d) (pos : r.size ≠ 0) : d.size ≠ 0 := by
  unfold Region.inside at sub
  omega

theorem Region.inside.separate (sub : r.inside d) (sep : d.apart f) : r.apart f := by
  simp only [Region.inside,Region.apart] at *
  omega

theorem Region.inside.private (sub : r.inside d) (ok : PrivateDisjoint h d) :
    PrivateDisjoint h r := by
  intro j lo hi
  apply ok
  · exact Nat.le_trans sub.1 lo
  · exact Nat.lt_of_lt_of_le hi sub.2

structure Subsite (child s : Site) : Prop where
  code : child.code = s.code
  shared : child.instancePtr = s.instancePtr
  low : child.stackLow = s.stackLow
  top : child.stackTop ≤ s.stackTop
  vector : child.args.inside s.stack

theorem Subsite.stack (nest : Subsite child s) : child.stack.inside s.stack := by
  have := nest.top
  simp only [Site.stack,Region.inside,nest.low]
  omega

theorem Subsite.sub (nest : Subsite child s) (mem : r ∈ child.data m) :
    ∃ d ∈ s.data m, r.inside d := by
  simp only [Site.data,nest.shared,List.mem_cons] at mem
  rcases mem with rfl | rfl | rest
  · exact ⟨_,List.mem_cons_self,nest.stack⟩
  · exact ⟨_,List.mem_cons_self,nest.vector⟩
  · exact ⟨_,.tail _ (.tail _ rest),.refl⟩

theorem Subsite.kept (nest : Subsite child s) (kept : Kept m X child h v w) : Kept m X s h v w := by
  intro k p bs old priv sep
  refine kept old priv ?_
  intro r mem
  obtain ⟨d,inside,sub⟩ := nest.sub mem
  exact (sub.separate (sep d inside).symm).symm

theorem Subsite.clean (nest : Subsite child s)
    (ok : ∀ r ∈ s.regions m im, PrivateDisjoint h r) :
    ∀ r ∈ child.regions m im, PrivateDisjoint h r := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl | rest
  · rw [nest.code]
    exact ok _ List.mem_cons_self
  · obtain ⟨d,inside,sub⟩ := nest.sub rest
    exact sub.private (ok _ (.tail _ inside))

theorem Subsite.placed (nest : Subsite child s) (outer : Placed s m im)
    (align : child.stackTop % 16 = 0) (vec : child.vector.toNat % 8 = 0)
    (room : child.stackLow + child.budget.toNat + 8 ≤ child.stackTop)
    (target : child.returnTo.toNat < 2^47) (sep : child.stack.apart child.args) :
    Placed child m im := by
  have below : ∀ r ∈ child.data m, r.size ≠ 0 → child.code + im.code.size ≤ r.base := by
    intro r mem pos
    obtain ⟨d,inside,sub⟩ := nest.sub mem
    rw [nest.code]
    exact Nat.le_trans (outer.afterCode d inside (sub.nonempty pos)) sub.1
  refine ⟨?_,?_,?_,below,align,room,target,?_⟩
  · apply List.pairwise_cons.mpr
    refine ⟨fun r mem => ?_,?_⟩
    · by_cases zero : r.size = 0
      · exact .inr (.inl zero)
      · exact .inr (.inr (.inl (below r mem zero)))
    rw [nest.shared]
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,?_⟩⟩
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact sep
      · exact nest.stack.separate (outer.stack (.tail _ rest))
    · intro r mem
      exact nest.vector.separate (outer.stack (.tail _ mem))
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp outer.separate).2).2
  · intro r mem
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [nest.code]
      exact outer.low _ List.mem_cons_self
    · obtain ⟨d,inside,sub⟩ := nest.sub rest
      exact Nat.lt_of_le_of_lt sub.2 (outer.low d (.tail _ inside))
  · intro r mem pos
    rw [nest.shared] at mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | rest
    · simpa only [Site.stack,nest.low] using outer.floor
    · exact vec
    · exact outer.aligned _ (.tail _ (.tail _ rest)) pos
  · rw [nest.shared,nest.code]
    exact outer.dispatchOK

#print axioms Subsite.placed
#print axioms Subsite.kept

end LeanExe.X86.Execution
