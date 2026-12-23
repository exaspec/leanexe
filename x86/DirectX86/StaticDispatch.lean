module

public import DirectX86.TransferAccess

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {sys : System} {X : Setting} {s : Site} {im : Native.Image} {m : Wasm.Module}
    {x y : Machine} {st t : Wasm.Store Guest} {args vs : List Wasm.Value} {idx : Nat}
    {v w : MachineView} {rc : UInt32} {op : Operation}

variable {fd iov count result : UInt32}

theorem dispatchIO (start : IsStart sys m im X s idx st (packet fd iov count result) x)
    (target : x.a.rip = pc base 0) (index : (x.a.gpr.get .rdx).toNat = idx)
    (which : idx ≤ 1) :
    Path X (atIO s x.a x.v idx fd (if validIO idx fd iov count result then 0x6a else 0xe3))
      x.a x.v := by
  have old : Consistent X st.host x.v := start.2.2.1
  have ready := start.1
  have size : 4 ≤ s.count := vector_space start
  have pos : 0 < s.count := by omega
  refine (startHead (n := fd) old.code ready target index pos rfl).bind ?_
  rintro b _ ⟨rfl, head⟩
  exact checkIO old.code head which
    (arg32 ready.placed pos ready.params rfl)
    (arg32 ready.placed pos ready.params rfl)
    (arg32 ready.placed pos ready.params rfl)

theorem dispatchBuffer (start : IsStart sys m im X s idx st (packet fd 0 1 8) x)
    (target : x.a.rip = pc base 0) (index : (x.a.gpr.get .rdx).toNat = idx)
    (fixed : s.instancePtr = layout) (limit : capacity m = 65535)
    (which : idx ≤ 1) (valid : validFd idx fd) :
    Path X (checked s x.a x.v idx fd st.mem) x.a x.v := by
  have old : Consistent X st.host x.v := start.2.2.1
  have ok : validIO idx fd 0 1 8 := ⟨valid, rfl, rfl, rfl⟩
  have path := dispatchIO start target index which
  rw [ite_eq_left ok] at path
  refine path.bind ?_
  rintro b _ ⟨rfl, rip, regs⟩
  have bytes := start.1.data.bytes
  have field := start.1.data.pages
  rw [limit, fixed] at bytes
  rw [fixed] at field
  exact checkWindow old.code regs rip fixed which (limit ▸ start.1.data.limit) field bytes

theorem reject {b : IntRegs} {msg : String} (start : IsStart sys m im X s idx st args x)
    (rc : failure msg = 5 ∨ failure msg = 2)
    (rip : b.rip = pc base (faultPC (failure msg).toBitVec)) (same : Saved x.a b) :
    Process X sys (replied m im X s (sys.host X) x (.Trap st msg)) ⟨b,x.v,x.f⟩ := by
  have d := unchanged start
  have ret := d.writes.resume start d.state.code
  have error : (failure msg).toBitVec = 5 ∨ (failure msg).toBitVec = 2 := by
    rcases rc with eq | eq <;> rw [eq] <;> decide
  refine Process.ofPath (ret.reject rip error same) ?_
  exact fun _ _ back => .done (d.returned (rc := failure msg) start back rfl)

theorem dispatcher {answer : Wasm.HostResult Guest}
    (rule : RequestCase sys st idx args answer)
    (start : IsStart sys m im X s idx st args x)
    (target : x.a.rip = pc base 0) (index : (x.a.gpr.get .rdx).toNat = idx)
    (fixed : s.instancePtr = layout) (limit : capacity m = 65535) :
    Process X sys (replied m im X s (sys.host X) x answer) x := by
  cases rule with
  | invalid which bad rc =>
    have path := dispatchIO start target index which
    rw [ite_eq_right bad] at path
    refine Process.ofPath path ?_
    rintro b _ ⟨rfl, rip, regs⟩
    exact reject start (.inl rc) (by rw [rc]; exact rip) regs.toSaved
  | bounds which valid bad rc =>
    refine Process.ofPath (dispatchBuffer start target index fixed limit which valid) ?_
    rintro b _ ⟨rfl, h⟩
    rw [ite_eq_right bad] at h
    exact reject start (.inr rc) (by rw [rc]; exact h.1) h.2
  | io offer ok =>
    have fits : 4 ≤ s.count := vector_space start
    refine Process.ofPath (dispatchBuffer start target index fixed limit
      offer.valid.1 offer.valid.2) ?_
    rintro b _ ⟨rfl, h⟩
    rw [ite_eq_left ok] at h
    exact offer.process ok start fixed (by omega) h.1 h.2
  | exit code =>
    have old : Consistent X st.host x.v := start.2.2.1
    have delivery := exitDelivery start code
    have ret := delivery.writes.resume start delivery.state.code
    have pos : 1 ≤ s.count := vector_space start
    refine Process.ofPath (startHead (n := code) old.code start.1 target index pos rfl) ?_
    rintro b _ ⟨rfl, head⟩
    refine Process.ofPath (procExit (old := st.host.world.status.toBitVec)
      old.code head old.status ret) ?_
    exact fun _ _ back => .done (delivery.returned (rc := 256) start back rfl)

theorem System.callback {outer : Site} (fixed : outer.instancePtr = layout)
    (imports : m.imports = Verified.Wasi.ABI.imports) (limit : capacity m = 65535)
    {r : Request Guest} {post : Machine → Prop}
    (call : Execution.callback m im X outer (sys.host X) r x post) :
    Process X sys post x := by
  obtain ⟨s, f, bound, dispatch, _, next⟩ := call
  have atInstance := bound.shared.trans fixed
  have target := dispatch.target
  rw [atInstance] at target
  have native := dispatcher (dispatchCase imports dispatch) dispatch.ready target dispatch.index
    atInstance limit
  exact native.bind fun y reply => .done (next y reply)

theorem runGuest {top : Nat} {post : Machine → Prop} {requests : List (Request Guest)}
    (run : Runs X (callback sum im X (site top) (sys.host X)) post requests x) :
    Process X sys post x :=
  Process.of_runs run fun _ _ _ h => System.callback rfl sum_imports cap h

#print axioms dispatcher
#print axioms runGuest

end LeanExe.X86.StaticSum
