module

public import DirectX86.HostCall
public import DirectX86.FrameCall
public import DirectX86.CallerState
public import LeanExe.Encoding.Correctness

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot

structure Region where
  base : Nat
  size : Nat

def Region.apart (r s : Region) : Prop :=
  r.size = 0 ∨ s.size = 0 ∨ r.base + r.size ≤ s.base ∨ s.base + s.size ≤ r.base

def mapped (X : Setting) (v : MachineView) (addr : Nat) (bytes : List Byte) : Prop :=
  ∀ k : AccessKind, k = .read ∨ k = .write →
    PointsTo v.kernel.space X.footprint v.mem k addr bytes

def word (X : Setting) (v : MachineView) (addr : Nat) (x : U64) :=
  mapped X v addr x.toBytes

def capacity (m : Wasm.Module) : Nat :=
  if m.memory.isSome then m.memoryCap else 0

def hasType : Wasm.Value → Wasm.ValueType → Prop
  | .i32 _, .i32 | .i64 _, .i64 | .f32 _, .f32 | .f64 _, .f64 => True
  | _, _ => False

def typed : List Wasm.Value → List Wasm.ValueType → Prop
  | [], [] => True
  | v :: vs, t :: ts => hasType v t ∧ typed vs ts
  | _, _ => False

def signature (m : Wasm.Module) (i : Nat) : Option Wasm.FuncType :=
  if i < m.imports.length then
    m.imports[i]?.map fun d => ⟨d.params, d.results⟩
  else m.funcs[i - m.imports.length]?.map Wasm.Encoding.Spec.signature

structure Instance where
  base : U64
  globals : U64
  heap : U64
  dispatch : U64

def Instance.regions (l : Instance) (m : Wasm.Module) : List Region :=
  [⟨l.base.toNat, 48⟩, ⟨l.globals.toNat, 8*m.globals.length⟩,
    ⟨l.heap.toNat, 65536 * capacity m⟩]

structure Shape {α : Type} (m : Wasm.Module) (st : Wasm.Store α) : Prop where
  distinct : (st.globalIds.take m.globals.length).Nodup
  types : typed st.globals.globals (m.globals.map fun g => g.declaredType.getD .i32)
  limit : st.mem.pages ≤ capacity m
  growth : m.memory.isSome → st.memoryCap m 0 = capacity m
  unused : ∀ i, 65536 * st.mem.pages ≤ i → i < 65536 * capacity m → st.mem.bytes i = 0

structure Data {α : Type} (m : Wasm.Module) (X : Setting) (l : Instance)
    (st : Wasm.Store α) (v : MachineView) (balance : U64) : Prop extends Shape m st where
  base : word X v l.base.toNat l.heap
  pages : word X v (l.base.toNat + 8) (Bits.ofNat 64 st.mem.pages)
  cap : word X v (l.base.toNat + 16) (Bits.ofNat 64 (capacity m))
  table : word X v (l.base.toNat + 24) l.globals
  funds : word X v (l.base.toNat + 32) balance
  callback : word X v (l.base.toNat + 40) l.dispatch
  global : ∀ i x, st.globals.globals[i]? = some x →
    ∃ w, Represents w x ∧ word X v (l.globals.toNat + 8*i) w
  bytes : ∀ i, i < 65536 * capacity m →
    mapped X v (l.heap.toNat + i) [(st.mem.bytes i).toBitVec]

structure Site where
  instancePtr : Instance
  code : Nat
  stackLow : Nat
  stackTop : Nat
  vector : U64
  count : Nat
  returnTo : U64
  budget : U64

def Site.stack (s : Site) : Region := ⟨s.stackLow, s.stackTop - s.stackLow⟩

def Site.stackBytes (s : Site) : Nat := s.stackTop - (s.stackLow + 8)

def Site.args (s : Site) : Region := ⟨s.vector.toNat, 8*s.count⟩

def Site.regions (s : Site) (m : Wasm.Module) (im : Native.Image) : List Region :=
  ⟨s.code, im.code.size⟩ :: s.stack :: s.args :: s.instancePtr.regions m

structure Placed (s : Site) (m : Wasm.Module) (im : Native.Image) : Prop where
  apart : (s.regions m im).Pairwise Region.apart
  low : ∀ r ∈ s.regions m im, r.base + r.size < 2^47
  aligned : ∀ r ∈ s.stack :: s.args :: s.instancePtr.regions m, r.size ≠ 0 → r.base % 8 = 0
  afterCode : ∀ r ∈ s.stack :: s.args :: s.instancePtr.regions m,
    r.size ≠ 0 → s.code + im.code.size ≤ r.base
  call : s.stackTop % 16 = 0
  room : s.stackLow + 8 ≤ s.stackTop
  returnOK : s.returnTo.toNat < 2^47
  dispatchOK : m.imports ≠ [] → s.instancePtr.dispatch ≠ 0 ∧
    s.instancePtr.dispatch.toNat < 2^47 ∧
    (s.instancePtr.dispatch.toNat < s.code ∨ s.code + im.code.size ≤ s.instancePtr.dispatch.toNat)

def Installed (X : Setting) (v : MachineView) (s : Site) (im : Native.Image) :=
  PointsTo v.kernel.space X.footprint v.mem .execute s.code (im.code.data.toList.map UInt8.toBitVec)

def processorFeatures : List Feature := [.cmov,.sse,.sse2,.sse41]

theorem feature_dialect :
    Encode.baseline .long64 processorFeatures = Native.dialect := rfl

structure Prepared {α : Type} (m : Wasm.Module) (im : Native.Image) (idx : Nat) (X : Setting)
    (s : Site) (args : List Wasm.Value) (st : Wasm.Store α) (a : IntRegs)
    (v : MachineView) : Prop where
  placed : Placed s m im
  apart : v.kernel.space.Apart
  policy : Budget.restartSafe X.config
  cpu : X.config.Supports processorFeatures
  code : Installed X v s im
  rsp : (a.gpr.get .rsp).toNat + 8 = s.stackTop
  df : a.flags.df = false
  inst : a.gpr.get .rdi = s.instancePtr.base
  arg : a.gpr.get .rsi = s.vector
  saved : word X v (s.stackTop - 8) s.returnTo
  frame : ∀ i, s.stackLow + 8*(i+1) ≤ s.stackTop → ∃ x, word X v (s.stackLow + 8*i) x
  fits : ∃ t, signature m idx = some t ∧ typed args t.params ∧
    max t.params.length t.results.length ≤ s.count
  params : VectorAt X v s.vector args
  writable : ∀ i, i < s.count → ∃ x, word X v (s.vector.toNat + 8*i) x
  data : Data m X s.instancePtr st v s.budget

structure Ready {α : Type} (m : Wasm.Module) (im : Native.Image) (idx : Nat) (X : Setting)
    (s : Site) (args : List Wasm.Value) (st : Wasm.Store α) (a : IntRegs)
    (v : MachineView) : Prop extends Prepared m im idx X s args st a v where
  rip : ∃ off, im.entries[idx]? = some off ∧ a.rip = pc s.code off

end LeanExe.X86.Execution
