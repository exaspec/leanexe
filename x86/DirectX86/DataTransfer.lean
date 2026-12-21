module

public import DirectX86.StackReturn
public import DirectX86.InstanceCells

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

def Site.buffer (s : Site) (i : Nat) := s.localByte i ∨ s.args.contains i

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

variable {balance next : U64}

theorem Site.buffer_owned (hit : s.buffer i) : s.owned m i := by
  rcases hit with localMem | arg
  · exact Site.owns_local localMem
  · exact ⟨s.args, by simp [data], arg⟩

theorem Placed.buffer_clear (place : Placed s m im) {r : Region}
    (mem : r ∈ [s.globals m,s.heap m]) : clear s.buffer r := by
  rintro i hit ((stack | money) | arg)
  · exact (place.stack (.tail _ (.tail _ mem))).exclude stack hit
  · exact (place.context mem).exclude (Site.in_context money) hit
  · exact (place.args (.tail _ mem)).exclude arg hit

theorem Placed.header_clear (place : Placed s m im) {p : Nat}
    (low : s.instancePtr.base.toNat ≤ p)
    (high : p + 8 ≤ s.instancePtr.base.toNat + 48)
    (away : p+8 ≤ s.instancePtr.base.toNat+32 ∨ s.instancePtr.base.toNat+40 ≤ p) :
    clear s.buffer ⟨p,8⟩ := by
  intro i hit
  have mid : s.context.contains i := by
    simp only [Site.context,Region.contains] at *
    omega
  rintro ((stack | money) | arg)
  · exact (place.stack (by simp)).exclude stack mid
  · simp only [Site.debit,Region.contains] at money hit
    omega
  · exact (place.args (by simp)).exclude arg mid

theorem Data.transfer (data : Data m X s.instancePtr st v balance) (place : Placed s m im)
    (writes : Writes X s.buffer v w) (funds : word X w s.debit.base next) :
    Data m X s.instancePtr st w next := by
  refine ⟨data.toShape, writes.word data.base ?_,writes.word data.pages ?_,
    writes.word data.cap ?_,writes.word data.table ?_,funds,writes.word data.callback ?_,?_,?_⟩
  · exact place.header_clear (by omega) (by omega) (by omega)
  · exact place.header_clear (by omega) (by omega) (by omega)
  · exact place.header_clear (by omega) (by omega) (by omega)
  · exact place.header_clear (by omega) (by omega) (by omega)
  · exact place.header_clear (by omega) (by omega) (by omega)
  · intro i x read
    have lt := (List.getElem?_eq_some_iff.mp read).1
    rw [data.toShape.length] at lt
    obtain ⟨word,rep,held⟩ := data.global i x read
    refine ⟨_,rep,writes.word held ?_⟩
    intro j hit
    apply place.buffer_clear (r := s.globals m) (.head _)
    simp only [Site.globals, Region.contains] at *
    omega
  · intro i lt k access
    apply writes.keep (data.bytes i lt k access)
    intro j hit
    apply place.buffer_clear (r := s.heap m) (by simp)
    simp only [Site.heap,Region.contains,List.length_cons,List.length_nil] at *
    omega

theorem Data.stable (data : Data m X s.instancePtr st v balance) (place : Placed s m im)
    (writes : Writes X P v w) (allowed : ∀ i, P i → s.stack.contains i ∨ s.args.contains i) :
    Data m X s.instancePtr st w balance := by
  refine data.transfer place (writes.weaken ?_) (writes.word data.funds ?_)
  · intro i hit
    exact (allowed i hit).imp_left Or.inl
  · intro i debit hit
    rcases allowed i hit with stack | arg
    · exact place.stack_debit.exclude stack debit
    · exact (place.args (by simp)).exclude arg (Site.in_context debit)

theorem Kept.trans (first : Kept m X s h v w) (second : Kept m X s h w u) :
    Kept m X s h v u := fun held priv sep => second (first held priv sep) priv sep

theorem Writes.preserves (writes : Writes X (s.owned m) v w)
    (stable : h.stable X) (clean : ∀ r ∈ s.regions m im, PrivateDisjoint h r)
    {z : α} (world : h.world z v) : h.world z w := by
  refine writes.world world stable ?_
  rintro i ⟨r,mem,inside⟩
  exact clean r (.tail _ mem) i inside.1 inside.2

#print axioms Data.transfer
#print axioms Data.stable

end LeanExe.X86.Execution
