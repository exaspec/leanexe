module

public import DirectX86.HostWrites

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

structure Delivered (m : Wasm.Module) (X : Setting) (s : Site) (x : Machine) (st : Wasm.Store Guest)
    (vs : List Wasm.Value) (w : MachineView) : Prop where
  writes : HostWrites m s X x.v w
  state : Consistent X st.host w
  data : Data m X s.instancePtr st w s.budget
  result : VectorAt X w s.vector vs

variable {sys : System} {X : Setting} {s : Site} {im : Native.Image} {m : Wasm.Module}
    {x y : Machine} {st t : Wasm.Store Guest} {args vs : List Wasm.Value} {idx : Nat}
    {v w : MachineView} {rc : UInt32} {op : Operation}

theorem Delivered.returned (delivery : Delivered m X s x t vs w)
    (start : IsStart sys m im X s idx st args x)
    (done : Resumed s x.a rc.toBitVec w y.a y.v) (fp : y.f = x.f) :
    Returned m im X s (sys.host X) x t rc vs y := by
  have change := delivery.writes
  have eq := Writes.kernel change
  have kernel : y.v.kernel = x.v.kernel := by rw [done.view]; exact eq
  refine ⟨done.atPC, done.sp, done.rc, done.regs, done.i, done.ptr, done.direction,
    fp.symm ▸ start.2.1, done.view.symm ▸ delivery.result, ?_, done.view.symm ▸ delivery.data,
    done.view.symm ▸ delivery.state, by rw [kernel]; exact start.1.apart,
    done.view.symm ▸ change.installed start, ?_, done.view.symm ▸ change.kept⟩
  · intro i lt
    obtain ⟨_, held⟩ := start.1.writable i lt
    exact held.refresh kernel
  · intro i fits
    obtain ⟨_, held⟩ := start.1.frame i fits
    exact held.refresh kernel

theorem Delivered.possible (delivery : Delivered m X s x t vs w)
    (start : IsStart sys m im X s idx st args x) (rc : UInt32) :
    ∃ y, Returned m im X s (sys.host X) x t rc vs y := by
  let a := {(x.a.set .rsp (Bits.ofNat 64 s.stackTop)).set .rax (widen rc) with rip := s.returnTo}
  have sp : (Bits.ofNat 64 s.stackTop).toNat = s.stackTop := by
    have := start.1.placed.top
    exact Nat.mod_eq_of_lt (show s.stackTop < 2^64 by omega)
  have val : (widen rc).setWidth 32 = rc.toBitVec := by simp [widen]
  refine ⟨⟨a,w,x.f⟩, delivery.returned start
    ⟨rfl, sp, val, ?_, rfl, rfl, start.1.df, rfl⟩ rfl⟩
  rintro g (rfl|rfl|rfl|rfl) <;> rfl

theorem noResults (start : IsStart sys m im X s idx st args x) :
    VectorAt X w s.vector [] := by
  have h := start.1.params.1
  exact ⟨by simp; omega, by simp⟩

theorem unchanged (start : IsStart sys m im X s idx st args x) :
    Delivered m X s x st [] x.v :=
  ⟨Writes.refl, start.2.2.1, start.1.data, noResults start⟩

theorem exitDelivery (start : IsStart sys m im X s idx st args x) (code : UInt32) :
    Delivered m X s x (afterExit st code) [] (recordExit x.v code) := by
  have old : Consistent X st.host x.v := start.2.2.1
  have apart := start.1.apart
  have change : Writes X exitArea x.v (recordExit x.v code) :=
    Writes.put apart fun _ lo hi => ⟨lo, hi⟩
  have writes : HostWrites m s X x.v (recordExit x.v code) :=
    change.weaken fun _ h => Or.inl h
  refine ⟨writes, ?_, writes.data start
    ⟨start.1.data.distinct, start.1.data.types, start.1.data.limit, start.1.data.growth,
      start.1.data.unused⟩ rfl rfl ?_, noResults start⟩
  · refine ⟨⟨change.keep old.code.held ?_, old.code.low⟩, ?_, old.log, ?_⟩
    · intro i inside hit
      change 0x401000 ≤ i ∧ i < 0x401000+311 at inside
      change 0x41a5b0 ≤ i ∧ i < 0x41a5b0+4 at hit
      omega
    · have eq : (afterExit st code).host.world.status = cleanStatus code := by
        change cleanStatus code.toUInt64.toUInt32 = _
        simp
      rw [eq]
      have len : (bytes32 (cleanStatus code)).length = (bytes32 st.host.world.status).length :=
        by simp only [bytes32, Encode.length_toBytes]
      exact mapped.put old.status apart len
    · change outputWords x.v.trace =
        Demos.StreamFold.stdoutWords (st.host.events ++ [.exit code.toUInt64])
      rw [Demos.StreamFold.stdoutWords_exit]
      exact old.output
  · intro i lt k perm
    refine change.keep (start.1.data.bytes i lt k perm) ?_
    intro j here hit
    change s.instancePtr.heap.toNat+i ≤ j ∧ j < s.instancePtr.heap.toNat+i+1 at here
    refine start.2.2.2.2 (s.heap m) (by simp [Site.regions, Site.heap, Instance.regions])
      j ?_ ?_ (Or.inr hit)
    all_goals simp only [Site.heap]; omega

#print axioms Delivered.possible
#print axioms exitDelivery

end LeanExe.X86.StaticSum
