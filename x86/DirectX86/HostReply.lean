module

public import DirectX86.DataTransfer
public import DirectX86.HostVector

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot Native.Typed

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {h : Host α} {st t : Wasm.Store α} {idx n base i off : Nat}
    {v w : MachineView} {x y : Machine} {args vs : List Wasm.Value}
    {ts : List Wasm.ValueType}

def replyWith (s : Site) (x : Machine) (status : UInt32) (vs : List Wasm.Value) : Machine :=
  let a := (x.a.set .rsp (Bits.ofNat 64 s.stackTop)).set .rax (status.toBitVec.setWidth 64)
  ⟨{a with rip := s.returnTo}, storeValues x.v s.vector vs, x.f⟩

theorem Start.replyWith (start : Start m im X s h idx st args x) (stable : h.stable X)
    (status : UInt32) (types : typed vs ts) (space : vs.length ≤ s.count) :
    Returned m im X s h x st status vs (Execution.replyWith s x status vs) := by
  have placed := start.1.placed
  have low : s.vector.toNat + 8*s.count < 2^47 := placed.low s.args (by simp [Site.regions])
  have words : WordsAt X x.v s.vector.toNat s.count := start.1.writable
  obtain ⟨write, values, rest⟩ := words.store start.1.apart low types space
  have own := write.weaken (Q := s.owned m) (fun _ hit => ⟨s.args, by simp [Site.data], hit⟩)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, start.1.df, start.2.1, values, rest,
    start.1.data.stable placed write (fun _ hit => .inr hit),
    own.preserves stable start.2.2.2.2 start.2.2.1, start.1.apart,
    own.installed placed start.1.code, ?_, own.kept⟩
  · simp only [Execution.replyWith, IntRegs.set, Table.get_set]
    have := placed.top
    change s.stackTop % 2^64 = s.stackTop
    omega
  · simp [Execution.replyWith, IntRegs.set, Table.get_set_self]
  · rintro g (rfl|rfl|rfl|rfl) <;> simp [Execution.replyWith, IntRegs.set, Table.get_set]
  · simp [Execution.replyWith, IntRegs.set, Table.get_set]
  · simp [Execution.replyWith, IntRegs.set, Table.get_set]
  · intro i lt
    obtain ⟨u, held⟩ := start.1.frame i lt
    refine ⟨u, write.word held ?_⟩
    intro j inside
    apply (placed.stack (r := s.args) (by simp)).exclude
    simp only [Region.contains, Site.stack] at inside ⊢
    omega

def Host.stateless (h : Host α) (m : Wasm.Module) : Prop :=
  ∀ (i : Nat) (d : ImportDecl), m.imports[i]? = some d → ∃ f : HostFn α, h.env.funcs[i]? = some f ∧
    ∀ st args, typed args d.params →
      match f.invoke st args with
      | .Return vs t => typed vs.reverse d.results ∧ t = st
      | .Trap t _ => t = st
      | .Throw .. => False

theorem Host.stateless.resolved (pure : h.stateless m) : h.resolved m := by
  intro i d atD
  obtain ⟨f, atF, spec⟩ := pure i d atD
  refine ⟨f, atF, ?_⟩
  intro st args types shape ok
  have answer := spec st args types
  cases eq : f.invoke st args <;> rw [eq] at answer <;> dsimp only at answer ⊢
  · obtain ⟨output, rfl⟩ := answer
    exact ⟨output, shape, ok⟩
  · subst_vars
    exact ⟨shape, ok⟩

theorem Host.stateless.reply (pure : h.stateless m) (stable : h.stable X) :
    ∀ s r x f, DispatchAt m im X s h r x f →
      ∃ y, replied m im X s h x (f.invoke r.store r.args) y ∧
        y.v.kernel = x.v.kernel ∧ y.v.trace = x.v.trace := by
  intro s r x f call
  let d := m.imports[r.index]'call.imported
  have atD : m.imports[r.index]? = some d := List.getElem?_eq_getElem call.imported
  obtain ⟨_, atF, spec⟩ := pure _ _ atD
  cases Option.some.inj (atF.symm.trans call.function)
  obtain ⟨ty, sig, types, space⟩ := call.ready.1.fits
  simp only [signature, call.imported, ↓reduceIte, atD, Option.map_some, Option.some.injEq] at sig
  subst ty
  have answer := spec r.store r.args types
  cases eq : f.invoke r.store r.args <;> rw [eq] at answer <;> dsimp only at answer
  · obtain ⟨output, rfl⟩ := answer
    exact ⟨_, call.ready.replyWith stable 0 output
      (output.length.le.trans ((Nat.le_max_right ..).trans space)),rfl,rfl⟩
  · subst_vars
    exact ⟨_, call.ready.replyWith stable _ (ts := []) (vs := []) trivial (Nat.zero_le _),rfl,rfl⟩

theorem Host.stateless.responsive (pure : h.stateless m) (stable : h.stable X) :
    h.responsive m im X := by
  intro s r x f call
  obtain ⟨y,answer,_⟩ := pure.reply stable s r x f call
  exact ⟨y,answer⟩

#print axioms Start.replyWith
#print axioms Host.stateless.responsive

end LeanExe.X86.Execution
