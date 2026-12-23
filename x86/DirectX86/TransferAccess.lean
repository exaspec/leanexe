module

public import DirectX86.TransferDelivery

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {sys : System} {X : Setting} {s : Site} {im : Native.Image} {m : Wasm.Module}
    {x y : Machine} {st t : Wasm.Store Guest} {args vs : List Wasm.Value} {idx : Nat}
    {v w : MachineView} {rc : UInt32} {op : Operation}

theorem Offer.access (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (start : IsStart sys m im X s idx st args x) (fixed : s.instancePtr = layout) :
    BufferOK X x.v (buffer (pointer st.mem)).toNat op := by
  have low : (pointer st.mem).toNat + (amount st.mem).toNat ≤ 65536 * capacity m := by
    have := ok.1.2.1
    have := start.1.data.limit
    unfold pointer amount
    omega
  have heap : GuestHeap m X s x.v st.mem := start.1.data.bytes
  have range := heap.read low
  rw [buffer_addr, ← fixed]
  cases offer with
  | read =>
    refine ⟨_, ?_, range⟩
    simp [raw, Wasm.Mem.readBytes]
  | write =>
    simp only [BufferOK, offered, Verified.Wasi.bytesOfList]
    exact range .read (.inl rfl)

theorem Offer.destination (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (start : IsStart sys m im X s idx st args x) (fixed : s.instancePtr = layout)
    (pos : 0 < s.count) (a : Answer op) :
    Destination X s (serviceView x.v (pointer st.mem) a) := by
  rw [← received_eq fixed]
  have bound := (offer.room ok start.1.data.toShape a).2
  have limit := vector_valid start pos
  have k : (StaticSum.received s x.v st.mem a).kernel = x.v.kernel := received_kernel a
  refine ⟨?_, vector_aligned start.1.placed pos, by omega, ?_, vector_word start pos k,
    by rw [k]; exact start.1.apart⟩
  · rw [countAddr, ← fixed]
    exact ⟨_, (offer.received ok start a).read32 (p := 8) bound⟩
  · have apart := start.1.placed.args (r := s.heap m) (by simp)
    unfold Execution.Region.apart at apart
    simp only [Site.args, Site.heap] at apart
    rw [countAddr, ← fixed]
    omega

theorem Offer.code (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (start : IsStart sys m im X s idx st args x) (fixed : s.instancePtr = layout) (a : Answer op) :
    HostCode X (serviceView x.v (pointer st.mem) a) := by
  have old : Consistent X st.host x.v := start.2.2.1
  rw [← received_eq fixed]
  refine ⟨(offer.copy ok start a).keep old.code.held ?_, old.code.low⟩
  exact fun i here hit => io_outside start i hit (.inl here)

theorem Offer.process {regs : IntRegs} (offer : Offer st.mem op)
    (valid : allowed op.number st.mem) (start : IsStart sys m im X s idx st args x)
    (fixed : s.instancePtr = layout) (pos : 0 < s.count)
    (rip : regs.rip = pc base 0xa6)
    (ready : TransferRegs s x.a op.number op.fd (pointer st.mem) (amount st.mem) regs) :
    Process X sys
      (replied m im X s (sys.host X) x (ioResult st (sys.answer st.host.world.log op)))
      ⟨regs,x.v,x.f⟩ := by
  have old : Consistent X st.host x.v := start.2.2.1
  rw [← old.log]
  let ans := sys.answer x.v.trace op
  have delivery := offer.delivery valid start pos ans
  have ret := delivery.writes.resume start delivery.state.code
  rw [completed_eq fixed] at ret
  refine Process.ofPath (readyIO old.code rip ready) ?_
  rintro b _ ⟨rfl, atPC, pending⟩
  refine issue (op := op) (v := x.v) (f := x.f) old.code atPC pending offer.length (offer.access valid start fixed) ?_
  intro y received
  refine Process.ofPath (received.returnPath (ans := ans)
    (offer.code valid start fixed ans) (offer.destination valid start fixed pos ans) ret) ?_
  intro c w back
  rw [← completed_eq fixed ans] at back
  exact .done (delivery.returned start back received.fp)

#print axioms Offer.process

end LeanExe.X86.StaticSum
