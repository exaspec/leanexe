module

public import DirectX86.TransferMemory

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Demos.StreamFold

variable {sys : System} {X : Setting} {s : Site} {im : Native.Image} {m : Wasm.Module}
    {x y : Machine} {st t : Wasm.Store Guest} {args vs : List Wasm.Value} {idx : Nat}
    {v w : MachineView} {rc : UInt32} {op : Operation}

theorem vector_space (start : IsStart sys m im X s idx st args x) : args.length ≤ s.count := by
  obtain ⟨ty, _, typedArgs, fits⟩ := start.1.fits
  rw [typedArgs.length]
  omega

theorem vector_valid (start : IsStart sys m im X s idx st args x) (pos : 0 < s.count) :
    s.vector.toNat + 8 < 2^47 := by
  have h : s.vector.toNat + 8*s.count < 2^47 :=
    start.1.placed.low s.args (by simp [Site.regions])
  omega

theorem vector_word (start : IsStart sys m im X s idx st args x) (pos : 0 < s.count)
    (eq : w.kernel = x.v.kernel) : ∃ u, word X w s.vector.toNat u := by
  obtain ⟨u, held⟩ := start.1.writable 0 pos
  exact held.refresh eq

theorem result_slot
    (start : IsStart sys m im X s idx st args x) (pos : 0 < s.count) (a : Answer op) :
    VectorAt X (completed s x.v st.mem a) s.vector [.i32 (errorOf a.result)] := by
  let v := counted s (StaticSum.received s x.v st.mem a) (countOf a.result)
  have same : v.kernel = x.v.kernel := received_kernel (s := s) (mem := st.mem) a
  have apart : v.kernel.space.Apart := by rw [same]; exact start.1.apart
  obtain ⟨word0, held⟩ := vector_word start pos same
  refine ⟨Nat.le_of_lt (vector_valid start pos), ?_⟩
  rintro (_|i) arg h
  · cases h
    let b := widen (errorOf a.result)
    have length : b.toBytes.length = word0.toBytes.length := by simp only [Encode.length_toBytes]
    exact ⟨b, by simp [Represents, b, widen], mapped.put held apart length .read (.inl rfl)⟩
  · simp at h

theorem extend_output (z : Guest) (a : Answer op) :
    stdoutWords (updateFiles z a).events = stdoutWords z.events ++ outputWords a.log := by
  change stdoutWords (z.events ++ [event op a]) = _
  cases op with
  | read => rw [event, stdoutWords_read, noOutput, List.append_nil]
  | write out bs =>
    cases out
    · rw [event, stdoutWords_write_stdout, written, ite_eq_left rfl]; rfl
    · rw [event, stdoutWords_write_stderr, written, ite_eq_right (by decide), List.append_nil]

theorem io_outside (start : IsStart sys m im X s idx st args x)
    (i : Nat) (hit : ioByte m s i) : ¬privateAt i := by
  rcases hit with slot | byte
  · exact start.2.2.2.2 s.args (by simp [Site.regions]) i slot.1 slot.2
  · exact start.2.2.2.2 (s.heap m) (by simp [Site.regions, Site.heap, Instance.regions]) i
      byte.1 byte.2

theorem Offer.delivery (offer : Offer st.mem op) (ok : allowed op.number st.mem)
    (start : IsStart sys m im X s idx st args x) (pos : 0 < s.count) (a : Answer op) :
    Delivered m X s x (afterIO st a) [.i32 (errorOf a.result)] (completed s x.v st.mem a) := by
  have all := offer.writes ok start pos a
  have writes : HostWrites m s X x.v (completed s x.v st.mem a) :=
    all.weaken fun _ hit => Or.inr hit
  have state := all.world (h := sys.host X) start.2.2.1 (sys.stable X) (io_outside start)
  change Consistent X _ _ at state
  have old : Consistent X st.host x.v := start.2.2.1
  refine ⟨writes, ⟨⟨state.code.held, state.code.low⟩, state.status, ?_, ?_⟩, writes.data start
    (offer.shape ok start.1.data.toShape a) ?_ rfl (offer.heap ok start pos a),
    result_slot start pos a⟩
  · rw [completed_trace, old.log]; rfl
  · rw [completed_trace, words_append, old.output, ← extend_output]; rfl
  · cases op <;> rfl

theorem System.responsive (sys : System) (im : Native.Image) (X : Setting)
    (imports : m.imports = Verified.Wasi.ABI.imports) : (sys.host X).responsive m im X := by
  rintro s ⟨i, st, args⟩ x fn dispatch
  have start : IsStart sys m im X s i st args x := dispatch.ready
  have reply : RequestCase sys st i args (fn.invoke st args) := dispatchCase imports dispatch
  change ∃ y, replied m im X s (sys.host X) x (fn.invoke st args) y
  clear dispatch
  generalize fn.invoke st args = r at reply ⊢
  cases reply with
  | invalid | bounds => exact (unchanged start).possible start _
  | exit code => exact (exitDelivery start code).possible start _
  | @io op offer ok =>
    have fits : 4 ≤ s.count := vector_space start
    exact (offer.delivery ok start (by omega) (sys.answer st.host.world.log op)).possible start 0

#print axioms System.responsive

end LeanExe.X86.StaticSum
