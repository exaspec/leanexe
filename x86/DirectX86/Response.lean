module

public import DirectX86.GuestMachine

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot

structure Host (α : Type) where
  env : Wasm.HostEnv α
  world : α → MachineView → Prop
  admits : α → Prop
  privateByte : Nat → Prop
  failure : String → UInt32
  nonzero : ∀ msg, failure msg ≠ 0

variable {α : Type}

def Host.stable (h : Host α) (X : Setting) : Prop :=
  ∀ z (v w : MachineView), h.world z v → w.kernel = v.kernel → w.trace = v.trace →
    (∀ {k : AccessKind} {a : Nat} {bs : List Byte},
      PointsTo v.kernel.space X.footprint v.mem k a bs →
      (∀ i, a ≤ i → i < a+bs.length → h.privateByte i) →
      PointsTo w.kernel.space X.footprint w.mem k a bs) → h.world z w

def Host.resolved (h : Host α) (m : Wasm.Module) : Prop :=
  ∀ (i : Nat) (d : Wasm.ImportDecl), m.imports[i]? = some d → ∃ f : Wasm.HostFn α,
    h.env.funcs[i]? = some f ∧
    ∀ (st : Wasm.Store α) args, typed args d.params → Shape m st → h.admits st.host →
      match f.invoke st args with
      | .Return vs t => typed vs.reverse d.results ∧ Shape m t ∧ h.admits t.host
      | .Trap t _ => Shape m t ∧ h.admits t.host
      | .Throw .. => False

theorem Host.resolved.length {h : Host α} {m : Wasm.Module} (ok : h.resolved m) :
    m.imports.length ≤ h.env.funcs.length := by
  apply Nat.le_of_not_lt
  intro missing
  obtain ⟨_,hit,_⟩ := ok _ _ (List.getElem?_eq_getElem missing)
  rw [List.getElem?_eq_none (Nat.le_refl _)] at hit
  contradiction

def PrivateDisjoint (h : Host α) (r : Region) : Prop :=
  ∀ i, r.base ≤ i → i < r.base + r.size → ¬ h.privateByte i

def Kept (m : Wasm.Module) (X : Setting) (s : Site) (h : Host α) (v w : MachineView) : Prop :=
  ∀ {k : AccessKind} {addr : Nat} {bs : List Byte},
    PointsTo v.kernel.space X.footprint v.mem k addr bs →
    PrivateDisjoint h ⟨addr, bs.length⟩ →
    (∀ r ∈ s.stack :: s.args :: s.instancePtr.regions m, Region.apart ⟨addr, bs.length⟩ r) →
    PointsTo w.kernel.space X.footprint w.mem k addr bs

structure Returned (m : Wasm.Module) (im : Native.Image) (X : Setting) (s : Site) (h : Host α)
    (x : Machine) (st : Wasm.Store α) (code : UInt32) (values : List Wasm.Value)
    (y : Machine) : Prop where
  rip : y.a.rip = s.returnTo
  rsp : (y.a.gpr.get .rsp).toNat = s.stackTop
  status : (y.a.gpr.get .rax).setWidth 32 = code.toBitVec
  retained : Retains x.a y.a
  instanceSave : y.a.gpr.get .r12 = x.a.gpr.get .r12
  vectorSave : y.a.gpr.get .r13 = x.a.gpr.get .r13
  direction : y.a.flags.df = false
  rounding : y.f.standard
  results : VectorAt X y.v s.vector values
  writable : ∀ i, i < s.count → ∃ v, word X y.v (s.vector.toNat + 8*i) v
  memory : Data m X s.instancePtr st y.v s.budget
  world : h.world st.host y.v
  apart : y.v.kernel.space.Apart
  installed : Installed X y.v s im
  frame : ∀ i, s.stackLow + 8*(i+1) ≤ s.stackTop → ∃ v, word X y.v (s.stackLow + 8*i) v
  caller : Kept m X s h x.v y.v

def replied (m : Wasm.Module) (im : Native.Image) (X : Setting) (s : Site)
    (h : Host α) (x : Machine) : Wasm.HostResult α → Machine → Prop
  | .Return vs st => Returned m im X s h x st 0 vs.reverse
  | .Trap st msg => Returned m im X s h x st (h.failure msg) []
  | .Throw .. => fun _ => False

def Start (m : Wasm.Module) (im : Native.Image) (X : Setting) (s : Site)
    (h : Host α) (i : Nat) (st : Wasm.Store α) (args : List Wasm.Value) (x : Machine) : Prop :=
  Prepared m im i X s args st x.a x.v ∧ x.f.standard ∧ h.world st.host x.v ∧
    h.admits st.host ∧ ∀ r ∈ s.regions m im, PrivateDisjoint h r

structure DispatchAt (m : Wasm.Module) (im : Native.Image) (X : Setting)
    (s : Site) (h : Host α) (r : Request α) (x : Machine) (f : Wasm.HostFn α) : Prop where
  ready : Start m im X s h r.index r.store r.args x
  target : x.a.rip = s.instancePtr.dispatch
  index : (x.a.gpr.get .rdx).toNat = r.index
  imported : r.index < m.imports.length
  function : h.env.funcs[r.index]? = some f

def Host.responsive (h : Host α) (m : Wasm.Module) (im : Native.Image) (X : Setting) : Prop :=
  ∀ s r x f, DispatchAt m im X s h r x f →
    ∃ y, replied m im X s h x (f.invoke r.store r.args) y

structure Site.Within (s outer : Site) (limit : Nat) : Prop where
  code : s.code = outer.code
  shared : s.instancePtr = outer.instancePtr
  low : s.stackLow = outer.stackLow
  top : s.stackTop ≤ outer.stackTop
  debit : ∃ d, d ≤ limit ∧ s.budget.toNat + d = outer.budget.toNat ∧
    outer.stackBytes ≤ s.stackBytes + d

/-- The host rule is available only at the instance's dispatcher and with
the request passed in the guest ABI.  The continuation accepts every reply
allowed by the specified host function. -/
def callbackAt (m : Wasm.Module) (im : Native.Image) (X : Setting) (outer : Site) (h : Host α)
    (limit : Nat)
    (r : Request α) (x : Machine) (post : Machine → Prop) : Prop :=
  ∃ (s : Site) (f : Wasm.HostFn α), s.Within outer limit ∧
    DispatchAt m im X s h r x f ∧
    (∃ y, replied m im X s h x (f.invoke r.store r.args) y) ∧
    ∀ y, replied m im X s h x (f.invoke r.store r.args) y → post y

abbrev callback (m : Wasm.Module) (im : Native.Image) (X : Setting) (outer : Site) (h : Host α) :=
  callbackAt m im X outer h outer.budget.toNat

variable {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site} {h : Host α}
    {x : Machine} {xs : List (Request α)} {p : Machine → Prop} {n k : Nat}
    {first second : Request α → Machine → (Machine → Prop) → Prop}

theorem callbackAt.realized {n : Nat} {r : Request α} {post : Machine → Prop}
    (step : callbackAt m im X s h n r x post) : ∃ y, post y := by
  obtain ⟨_, _, _, _, ⟨y, reply⟩, k⟩ := step
  exact ⟨y, k y reply⟩

theorem Runs.mapHost (run : Runs X first p xs x)
    (lift : ∀ r y post, first r y post → second r y post) : Runs X second p xs x := by
  induction run with
  | done now => exact .done now
  | compute step _ ih => exact .compute step ih
  | callback act _ ih => exact .callback (lift _ _ _ act) ih

theorem Runs.silent (run : Runs X first p [] x) : Runs X second p [] x := by
  generalize eq : ([] : List (Request α)) = xs at run
  induction run with
  | done now => exact .done now
  | compute step _ ih => exact .compute step (fun _ hit => ih _ hit eq)
  | callback => contradiction

theorem Runs.relax (run : Runs X (callbackAt m im X s h n) p xs x) (le : n ≤ k) :
    Runs X (callbackAt m im X s h k) p xs x := by
  refine run.mapHost ?_
  rintro _ _ _ ⟨child, f, bound, reply⟩
  obtain ⟨d, lt, debit⟩ := bound.debit
  exact ⟨child, f, {bound with debit := ⟨d, Nat.le_trans lt le, debit⟩}, reply⟩

end LeanExe.X86.Execution
