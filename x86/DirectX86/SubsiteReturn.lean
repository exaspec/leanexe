module

public import DirectX86.Subsite

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {st t : Wasm.Store α} {idx n base i off : Nat}
    {v w : MachineView} {x y : Machine} {args vs : List Wasm.Value}
    {ts : List Wasm.ValueType}

variable {child : Site} {status : UInt32} {z : Machine}

theorem Subsite.parent (nest : Subsite child s) (place : Placed s m im)
    (clean : ∀ d ∈ s.regions m im, PrivateDisjoint h d)
    (keep : Kept m X child h v w) {p : Nat} {val : U64}
    (inside : Region.inside ⟨p,8⟩ s.stack ∨ Region.inside ⟨p,8⟩ s.args)
    (lower : Region.apart ⟨p,8⟩ child.stack)
    (vector : Region.apart ⟨p,8⟩ child.args)
    (old : word X v p val) : word X w p val := by
  intro k access
  apply keep (old k access)
  · rcases inside with st | arg
    · exact st.private (clean _ (.tail _ List.mem_cons_self))
    · exact arg.private (clean _ (.tail _ (.tail _ List.mem_cons_self)))
  · intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact lower
    rcases List.mem_cons.mp mem with rfl | rest
    · exact vector
    rw [nest.shared] at rest
    rcases inside with st | arg
    · exact st.separate (place.stack (.tail _ rest))
    · exact arg.separate (place.args rest)

theorem Subsite.argument (nest : Subsite child s) (place : Placed s m im)
    (clean : ∀ d ∈ s.regions m im, PrivateDisjoint h d) (keep : Kept m X child h v w)
    (lt : i < s.count) {val} (old : word X v (s.vector.toNat+8*i) val) :
    word X w (s.vector.toNat+8*i) val := by
  have point : Region.inside ⟨s.vector.toNat+8*i,8⟩ s.args := by
    simp only [Region.inside, Site.args]
    omega
  have sep := place.stack (r := s.args) (by simp)
  exact nest.parent place clean keep (.inr point)
    (point.separate (nest.stack.separate sep).symm)
    (point.separate (nest.vector.separate sep).symm) old

theorem Subsite.frame (nest : Subsite child s) (place : Placed s m im)
    (clean : ∀ d ∈ s.regions m im, PrivateDisjoint h d)
    (top : child.stackTop % 8 = 0) (aligned : child.vector.toNat % 8 = 0)
    (frame : ∀ j, s.stackLow + 8*(j+1) ≤ s.stackTop → ∃ u, word X v (s.stackLow + 8*j) u)
    (keep : Kept m X child h v z.v) (back : Returned m im X child h y t status vs z)
    (bound : s.stackLow + 8*(i+1) ≤ s.stackTop) :
    ∃ u, word X z.v (s.stackLow + 8*i) u := by
  by_cases below : s.stackLow + 8*(i+1) ≤ child.stackTop
  · rw [← nest.low] at below ⊢
    exact back.frame _ below
  have := place.floor
  by_cases arg : child.args.contains (s.stackLow + 8*i)
  · simp only [Site.args, Region.contains] at arg
    let j := (s.stackLow + 8*i - child.vector.toNat) / 8
    have written := back.writable j (by dsimp [j]; omega)
    rwa [show child.vector.toNat + 8*j = s.stackLow + 8*i by dsimp [j]; omega] at written
  obtain ⟨val, held⟩ := frame i bound
  refine ⟨val, nest.parent place clean keep (.inl ?_) ?_ ?_ held⟩
  · simp only [Region.inside, Site.stack]
    omega
  · simp only [Region.apart, Site.stack, nest.low]
    omega
  · simp only [Region.contains, Region.apart, Site.args] at arg ⊢
    omega

#print axioms Subsite.frame

end LeanExe.X86.Execution
