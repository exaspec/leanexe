module

public import DirectX86.HostVector
public import DirectX86.Subsite

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {st t : Wasm.Store α} {idx n base i off : Nat}
    {v w : MachineView} {x y : Machine} {args vs : List Wasm.Value}
    {ts : List Wasm.ValueType}

structure Reentry (s : Site) where
  top : Nat
  count : Nat
  back : U64
  aligned : top % 16 = 0
  room : s.stackLow + 8 ≤ top
  below : top + 8*count + 8 ≤ s.stackTop
  target : back.toNat < 2^47

namespace Reentry

def site (r : Reentry s) : Site :=
  { s with stackTop := r.top, vector := Bits.ofNat 64 r.top, count := r.count, returnTo := r.back }

variable (r : Reentry s)

theorem vector (pl : Placed s m im) : r.site.vector.toNat = r.top := by
  have := pl.top
  have := r.below
  change r.top % 2^64 = r.top
  omega

theorem sub (pl : Placed s m im) : Subsite r.site s := by
  have := r.room
  have := r.below
  refine ⟨rfl, rfl, rfl, show r.top ≤ s.stackTop by omega, ?_⟩
  simp only [Site.args, Site.stack, Region.inside, r.vector pl]
  change _ ∧ r.top + 8*r.count ≤ _
  omega

theorem placed (pl : Placed s m im) : Placed r.site m im := by
  have := r.room
  have := r.aligned
  refine (r.sub pl).placed pl r.aligned ?_ r.room r.target ?_
  · rw [r.vector pl]
    omega
  · right; right; left
    rw [Site.args, r.vector pl]
    change s.stackLow + (r.top - s.stackLow) ≤ r.top
    omega

def push (v : MachineView) := putBytes v (r.top-8) r.back.toBytes

theorem pushed (start : Start m im X s h idx st args x) :
    Writes X r.site.stack.contains x.v (r.push x.v) ∧
    word X (r.push x.v) (r.top-8) r.back ∧
    (∀ j, s.stackLow + 8*(j+1) ≤ r.top → ∃ u, word X (r.push x.v) (s.stackLow + 8*j) u) ∧
    WordsAt X (r.push x.v) r.site.vector.toNat r.count := by
  have := r.room
  have := r.below
  have := r.aligned
  have := start.1.placed.floor
  have atAddr (p : Nat) (lo : s.stackLow ≤ p) (hi : p+8 ≤ s.stackTop) (al : p%8 = 0) :
      ∃ u, word X x.v p u := by
    have eq : s.stackLow + 8*((p-s.stackLow)/8) = p := by omega
    obtain ⟨u, held⟩ := start.1.frame ((p-s.stackLow)/8) (by omega)
    exact ⟨u, eq ▸ held⟩
  obtain ⟨u, old⟩ := atAddr (r.top-8) (by omega) (by omega) (by omega)
  have saved : word X (r.push x.v) (r.top-8) r.back := mapped.put old start.1.apart rfl
  refine ⟨Writes.put start.1.apart ?_, saved, ?_, ?_⟩
  · intro i lo hi
    change i < r.top-8+8 at hi
    change s.stackLow ≤ i ∧ i < s.stackLow + (r.top-s.stackLow)
    omega
  · intro j lt
    by_cases last : s.stackLow + 8*j = r.top-8
    · rw [last]
      exact ⟨_, saved⟩
    obtain ⟨u, old⟩ := start.1.frame j (by omega)
    exact ⟨u, mapped.keep old start.1.apart (.inl (show s.stackLow+8*j+8 ≤ r.top-8 by omega))⟩
  · rw [r.vector start.1.placed]
    intro j lt
    obtain ⟨u, held⟩ := atAddr (r.top+8*j) (by omega) (by omega) (by omega)
    exact ⟨u, mapped.keep held start.1.apart (.inr (show r.top-8+8 ≤ r.top+8*j by omega))⟩

end Reentry

#print axioms Reentry.pushed

end LeanExe.X86.Execution
