module

public import DirectX86.DepthStep

@[expose] public section

namespace LeanExe.X86.Execution.Depth
open Wasm Wasm.SmallStep

set_option maxRecDepth 12000

variable {peak : Nat → Nat} {n : Nat} {p q : Program} {i : Wasm.Instruction} {cs : List ControlFrame}
variable {α : Type} {m : Wasm.Module} {im : Native.Image} {k : Nat}
    {fs : List CallFrame} {s : List Nat} {r : RuntimeEnv α}

def inspect (m : Wasm.Module) (peak tax : Nat → Nat) (d : Nat) : Bool :=
  (List.range m.funcs.length).all fun j =>
    let i := j + m.imports.length
    tax i ≤ peak i && check peak (peak i - tax i) d m.funcs[j]!.body

def costs (m : Wasm.Module) (im : Native.Image) (tax : Nat → Nat) : Bool :=
  (List.range m.funcs.length).all fun j =>
    let i := j + m.imports.length
    charge m im i == tax i

theorem of_checks {tax : Nat → Nat} {d : Nat}
    (syntaxOK : inspect m peak tax d = true) (cost : costs m im tax = true) : Bound m im peak := by
  constructor
  intro i f defined found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have get : m.funcs[i-m.imports.length]! = f := by
    rw [getElem!_pos m.funcs _ lt]
    exact (List.getElem?_eq_some_iff.mp found).2
  have same := List.all_eq_true.mp cost _ (List.mem_range.mpr lt)
  have info := List.all_eq_true.mp syntaxOK _ (List.mem_range.mpr lt)
  simp only [Nat.sub_add_cancel defined, get, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    at same info
  rw [same]
  exact ⟨info.1, d, info.2⟩

theorem Invariant.within {a : Source α} (inv : Invariant m peak k a.frames a.config)
    (b : Bound m im peak) : Within m im k a := by
  intro n xs last path
  induction path with
  | nil => exact inv.fits
  | cons _ move _ ih =>
    cases move with
    | step step => exact ih (preserve b step inv)

theorem Bound.within {a : Source α} {env : HostEnv α} {idx : Nat} {st : Store α} {args}
    (b : Bound m im peak) (envLen : m.imports.length ≤ env.funcs.length)
    (ordinary : NoThrow env) (defined : m.imports.length ≤ idx) (fits : peak idx ≤ k)
    (entry : beginCall m im env idx st args a) : Within m im k a := by
  obtain ⟨init, cost⟩ := entry
  apply Invariant.within _ b
  simp only [initConfig, ite_eq_right (Nat.not_lt.mpr defined)] at init
  split at init
  · contradiction
  next f found =>
    obtain ⟨le, code⟩ := b.body _ _ defined found
    rw [← Except.ok.inj init, cost]
    refine Active.mk ?_ ?_ ?_ ⟨_, ?_, code, trivial⟩ trivial
    · exact RuntimeEnv.currentModule_mk1 _
    · simpa using envLen
    · simpa using ordinary
    · simp only [List.map_cons, List.map_nil, allocate, List.sum_cons, List.sum_nil]
      omega

#print axioms of_checks
#print axioms Bound.within

end LeanExe.X86.Execution.Depth
