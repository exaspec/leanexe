module

public import DirectX86.DepthStep
public import DirectX86.CallPeak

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
    (defined : m.imports.length ≤ idx) (fits : peak idx ≤ k)
    (entry : beginCall m im env idx st args a) : Within m im k a := by
  obtain ⟨init, cost⟩ := entry
  apply Invariant.within _ b
  simp only [initConfig, ite_eq_right (Nat.not_lt.mpr defined)] at init
  split at init
  · contradiction
  next f found =>
    obtain ⟨le, code⟩ := b.body _ _ defined found
    rw [← Except.ok.inj init, cost]
    left
    refine Active.mk ?_ ?_ ⟨_, ?_, code, trivial⟩ trivial
    · exact RuntimeEnv.currentModule_mk1 _
    · simpa using envLen
    · simp only [List.map_cons, List.map_nil, allocate, List.sum_cons, List.sum_nil]
      omega

theorem Bound.peak_bounds {α : Type} {m : Wasm.Module} {im : Native.Image}
    {limit : Nat → Nat} {i n : Nat} {h : Host α} {st t args xs out}
    (bound : Bound m im limit) (envLen : m.imports.length ≤ h.env.funcs.length)
    (defined : m.imports.length ≤ i)
    (p : Peak m im h i st args n xs t out) :
    charge m im i ≤ n ∧ n ≤ limit i := by
  obtain ⟨a,b,start,path,last,result⟩ := p.completes
  constructor
  · have fits : a.charges.sum ≤ n := by cases path <;> assumption
    simpa [Source.charges,start.2,allocate] using fits
  · have within := bound.within envLen defined (Nat.le_refl _) start
    exact p.least ⟨a,b,start,within.take path,last,result⟩

def calleeMax (used : Nat → Nat) : Nat → Program → Nat
  | 0, _ => 0
  | d+1, p => p.foldl (fun n op => max n (match op with
    | .block _ _ body .. | .loop _ _ body .. => calleeMax used d body
    | .iff _ _ y z .. => max (calleeMax used d y) (calleeMax used d z)
    | .call i => used i
    | _ => 0)) 0

/-- Propose peaks in definition order.  `inspect` checks every call against the completed table. -/
def estimate (m : Wasm.Module) (tax : Nat → Nat) (d : Nat) : Array Nat :=
  m.funcs.foldl (fun prev f =>
    prev.push (tax prev.size + calleeMax (fun i => prev[i]?.getD 0) d f.body))
    (Array.replicate m.imports.length 0)

def checkLimit (m : Wasm.Module) (im : Native.Image) (d i n : Nat) : Bool :=
  let tax := fun k => charge m im k
  let table := estimate m tax d
  let bound := fun k => table[k]?.getD 0
  decide (m.imports.length ≤ i) && decide (i < m.imports.length + m.funcs.length) &&
    decide (bound i ≤ n) && inspect m bound tax d

def Limit (m : Wasm.Module) (im : Native.Image) (i n : Nat) : Prop :=
  ∀ {α : Type} {env : HostEnv α} {st args a}, m.imports.length ≤ env.funcs.length →
    beginCall m im env i st args a → Within m im n a

theorem limit_of_check {m : Wasm.Module} {im : Native.Image} {d i n : Nat}
    (ok : checkLimit m im d i n = true) : Limit m im i n := by
  intro α env st args a len entry
  simp only [checkLimit, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact (of_checks ok.2 (by simp [costs])).within len ok.1.1.1 ok.1.2 entry

#print axioms of_checks
#print axioms Bound.within
#print axioms Bound.peak_bounds
#print axioms limit_of_check

end LeanExe.X86.Execution.Depth
