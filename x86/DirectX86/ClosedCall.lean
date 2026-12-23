module

public import DirectX86.PeakRun
public import DirectX86.PureCall

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a b : Source α} {h : Host α}
    {i n k : Nat} {st t : Store α} {args : List Value} {xs : List (Request α)}
    {out : ObservableOutcome} {ks : List StepKind}

variable {fn : Function} {vs : List Value} {X : _root_.X86.Demo.Setting}

def Host.empty : Host Unit where
  env := {funcs := []}
  world _ _ := True
  admits _ := True
  privateByte _ := False
  failure _ := 1
  nonzero _ := by decide

theorem Host.empty_stable : Host.empty.stable X := fun _ _ _ _ _ _ _ => trivial

theorem Host.resolved_of_empty (closed : m.imports = []) : h.resolved m := by
  intro i d hit
  simp [closed] at hit

theorem Host.responsive_of_empty (closed : m.imports = []) : h.responsive m im X := by
  intro s r x f call
  have imp := call.imported
  simp [closed] at imp

theorem Fuel.Balanced.path {c d : Config α} (steps : Steps c ks d)
    (balance : Fuel.Balanced ks n k) (m : Module) (im : Native.Image) (stack : List Activation) :
    ∃ final, Prefix m im (peak m im stack ks) ⟨c, stack⟩ [] ⟨d, final⟩ := by
  induction steps generalizing stack n with
  | refl => exact ⟨_, .nil (Nat.le_refl _)⟩
  | @cons _ kind _ _ _ step _ ih =>
    cases balance with
    | cons ok rest =>
      obtain ⟨final, path⟩ := ih rest (live m im stack kind)
      have move := Move.step (m := m) (im := im) (stack := stack) step
      rw [Sim.internal_empty ok] at move
      exact ⟨final, .cons (Nat.le_max_left ..) move (path.weaken (Nat.le_max_right ..))⟩

theorem Peak.of_success (v : Encoding.Spec.Validity.Module m) (closed : m.imports = [])
    (hit : m.funcs[i]? = some fn) (types : typed args fn.params)
    (ok : Shape m st) (admits : h.admits st.host)
    (res : Wasm.run k m i st args.reverse h.env = .Success vs t) :
    ∃ n, Peak m im h i st args n [] t (.done vs) := by
  let e : Fuel.Env α := ⟨m,h,v,Host.resolved_of_empty closed⟩
  have idx : e.m.imports.length + i = i := by simp [e, closed]
  have eval : Wasm.run k e.m (e.m.imports.length+i) st args.reverse e.h.env = .Success vs t :=
    by rw [idx]; exact res
  obtain ⟨kinds,steps,_,order⟩ := Sim.purePath (e := e) (im := im) (stack := []) (calls := [])
    hit types ⟨ok,admits⟩ (by simp [Fuel.Here]) eval
  have bal := (order (by decide) closed).2 0
  obtain ⟨final,path⟩ := bal.path steps m im [allocate m im (e.m.imports.length+i)]
  have entry := begin_defined (m := e.m) (im := im) (h := h) (st := st) (j := i) hit types
  suffices ∃ n, Peak e.m im h (e.m.imports.length+i) st args n [] t (.done vs) by
    rwa [idx] at this
  exact ⟨_,_,⟨e.backTo [] t vs,final⟩,kinds,entry,steps,rfl,path,rfl,rfl⟩

#print axioms Peak.of_success

end LeanExe.X86.Execution
