module

public import DirectX86.Delivery

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {sys : System} {X : Setting} {s : Site} {im : Native.Image} {m : Wasm.Module}
    {x y : Machine} {st t : Wasm.Store Guest} {args vs : List Wasm.Value} {idx : Nat}
    {v w : MachineView} {rc : UInt32} {op : Operation}

def copyPayload (s : Site) (v : MachineView) (mem : Wasm.Mem) (data : List UInt8) :
    Operation → MachineView
  | .read _ => putBytes v (s.instancePtr.heap.toNat + (pointer mem).toNat) (raw data)
  | .write .. => v

def received (s : Site) (v : MachineView) (mem : Wasm.Mem) (a : Answer op) :=
  noted (copyPayload s v mem a.input op) a.log

def counted (s : Site) (v : MachineView) (n : UInt32) :=
  putBytes v (s.instancePtr.heap.toNat + 8) (bytes32 n)

def completed (s : Site) (v : MachineView) (mem : Wasm.Mem) (a : Answer op) :=
  putBytes (counted s (received s v mem a) (countOf a.result))
    s.vector.toNat (widen (errorOf a.result)).toBytes

abbrev GuestHeap (m : Wasm.Module) (X : Setting) (s : Site) (v : MachineView) :=
  Heap X v s.instancePtr.heap.toNat (65536 * capacity m)

def ioByte (m : Wasm.Module) (s : Site) (i : Nat) :=
  s.args.contains i ∨ (s.heap m).contains i

theorem received_eq {mem : Wasm.Mem} (fixed : s.instancePtr = layout) (a : Answer op) :
    received s v mem a = serviceView v (pointer mem) a := by
  cases op <;> simp only [received, serviceView, serviced, copyPayload, transferred, fixed,
    buffer_addr, Answer.log]

theorem completed_eq {mem : Wasm.Mem} (fixed : s.instancePtr = layout) (a : Answer op) :
    completed s v mem a =
      resultView s (serviceView v (pointer mem) a) (countOf a.result) (errorOf a.result) := by
  rw [completed, received_eq fixed, counted, fixed]
  rfl

theorem received_kernel {mem : Wasm.Mem} (a : Answer op) :
    (received s v mem a).kernel = v.kernel := by cases op <;> rfl

theorem received_trace {mem : Wasm.Mem} (a : Answer op) :
    (received s v mem a).trace = v.trace ++ a.log := by cases op <;> rfl

theorem completed_trace {mem : Wasm.Mem} (a : Answer op) :
    (completed s v mem a).trace = v.trace ++ a.log := received_trace (s := s) (mem := mem) a

theorem Offer.room (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (valid : Shape m st) (a : Answer op) :
    (pointer st.mem).toNat + a.input.length ≤ 65536 * capacity m ∧ 12 ≤ 65536 * capacity m := by
  have := offer.fits ok a
  have := valid.limit
  have := ok.1.1
  omega

theorem Offer.copy (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (start : IsStart sys m im X s idx st args x) (a : Answer op) :
    Writes X (ioByte m s) x.v (copyPayload s x.v st.mem a.input op) := by
  have limit := (offer.room ok start.1.data.toShape a).1
  cases op with
  | write => exact Writes.refl
  | read =>
    refine Writes.put start.1.apart ?_
    intro i lo hi
    rw [raw_length] at hi
    right
    simp only [Site.heap, Execution.Region.contains]
    omega

theorem Offer.writes (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (start : IsStart sys m im X s idx st args x) (pos : 0 < s.count) (a : Answer op) :
    Writes X (ioByte m s) x.v {(completed s x.v st.mem a) with trace := x.v.trace} := by
  have limit := (offer.room ok start.1.data.toShape a).2
  have copy := offer.copy ok start a
  let c := copyPayload s x.v st.mem a.input op
  have sep : c.kernel.space.Apart := by
    have k : c.kernel = x.v.kernel := copy.kernel
    rw [k]
    exact start.1.apart
  have count : Writes X (ioByte m s) c (counted s c (countOf a.result)) := by
    refine Writes.put sep ?_
    intro i lo hi
    change i < s.instancePtr.heap.toNat + 8 + 4 at hi
    right
    simp only [Site.heap, Execution.Region.contains]
    omega
  have done : Writes X (ioByte m s) (counted s c (countOf a.result))
      (putBytes (counted s c (countOf a.result)) s.vector.toNat (widen (errorOf a.result)).toBytes) := by
    refine Writes.put sep ?_
    intro i lo hi
    change i < s.vector.toNat + 8 at hi
    left
    simp only [Site.args, Execution.Region.contains]
    omega
  have whole := copy.trans (count.trans done)
  exact ⟨whole.kernel, rfl, whole.keep⟩

theorem Offer.received (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (start : IsStart sys m im X s idx st args x) (a : Answer op) :
    GuestHeap m X s (StaticSum.received s x.v st.mem a) (payload st.mem a.input op) := by
  have limit := (offer.room ok start.1.data.toShape a).1
  have heap : GuestHeap m X s x.v st.mem := start.1.data.bytes
  cases op with
  | write => exact fun i lt => heap i lt
  | read => exact fun i lt => heap.write start.1.apart limit i lt

theorem Offer.heap (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (start : IsStart sys m im X s idx st args x) (pos : 0 < s.count) (a : Answer op) :
    GuestHeap m X s (completed s x.v st.mem a) (afterIO st a).mem := by
  have limit := (offer.room ok start.1.data.toShape a).2
  let buf := StaticSum.received s x.v st.mem a
  have sep : buf.kernel.space.Apart := by
    have k : buf.kernel = x.v.kernel := received_kernel a
    rw [k]
    exact start.1.apart
  have here : GuestHeap m X s (counted s buf (countOf a.result)) (afterIO st a).mem :=
    (offer.received ok start a).write32 (p := 8) sep limit (countOf a.result)
  have other := start.1.placed.args (r := s.heap m) (by simp)
  intro i lt
  refine mapped.keep (here i lt) sep ?_
  change s.instancePtr.heap.toNat+i+1 ≤ s.vector.toNat ∨
    s.vector.toNat+8 ≤ s.instancePtr.heap.toNat+i
  unfold Execution.Region.apart at other
  simp only [Site.args, Site.heap] at other
  omega

#print axioms Offer.writes
#print axioms Offer.heap

end LeanExe.X86.StaticSum
