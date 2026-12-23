module

public import DirectX86.StaticHost
public import DirectX86.ImportRun

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Wasm Verified.Wasi LeanExe.Wasi

abbrev packet (fd x y z : UInt32) : List Value := [.i32 fd, .i32 x, .i32 y, .i32 z]

abbrev pointer (m : Mem) := m.read32 0
abbrev amount (m : Mem) := m.read32 4

def offered (mem : Mem) : LeanExe.Bytes :=
  bytesOfList (mem.readBytes (pointer mem).toNat (amount mem).toNat)

inductive Offer (mem : Mem) : Operation → Prop
  | read : Offer mem (.read (amount mem).toUInt64)
  | write (out : Output) : Offer mem (.write out (offered mem))

def payload (mem : Mem) (data : List UInt8) : Operation → Mem
  | .read _ => mem.writeBytes (pointer mem).toNat data
  | .write .. => mem

def event (op : Operation) (a : Answer op) : LeanExe.Wasi.Event :=
  match op with
  | .read cap => .read cap (.returned a.err (bytesOfList a.input))
  | .write out bs => .write out bs (.returned a.err a.count)

def updateFiles (z : Guest) {op : Operation} (a : Answer op) : Guest :=
  ⟨z.world.extend a, z.events ++ [event op a]⟩

def afterIO (st : Store Guest) {op : Operation} (a : Answer op) : Store Guest :=
  {st with
    mem := (payload st.mem a.input op).write32 8 (countOf a.result)
    host := updateFiles st.host a}

def ioResult (st : Store Guest) {op : Operation} (a : Answer op) : HostResult Guest :=
  .Return [.i32 (errorOf a.result)] (afterIO st a)

def afterExit (st : Store Guest) (code : UInt32) : Store Guest :=
  {st with host := ⟨{st.host.world with exit := some code.toUInt64},
                    st.host.events ++ [.exit code.toUInt64]⟩}

inductive RequestCase (sys : System) (st : Store Guest) :
    Nat → List Value → HostResult Guest → Prop
  | invalid {idx fd x y z msg} (which : idx ≤ 1)
      (bad : ¬validIO idx fd x y z) (rc : failure msg = 5) :
      RequestCase sys st idx (packet fd x y z) (.Trap st msg)
  | bounds {idx fd msg} (which : idx ≤ 1) (valid : validFd idx fd)
      (bad : ¬allowed idx st.mem) (rc : failure msg = 2) :
      RequestCase sys st idx (packet fd 0 1 8) (.Trap st msg)
  | io {op} (offer : Offer st.mem op) (valid : allowed op.number st.mem) :
      RequestCase sys st op.number (packet op.fd 0 1 8)
        (ioResult st (sys.answer st.host.world.log op))
  | exit (code : UInt32) :
      RequestCase sys st 2 [.i32 code] (.Trap (afterExit st code) exitTrap)

variable {op : Operation} {mem : Mem} {sys : System} {st : Store Guest}

theorem Offer.length (h : Offer mem op) : op.requested = (amount mem).toNat := by
  cases h with
  | read => simp [Operation.requested]
  | write => simp [Operation.requested, offered, Mem.readBytes]

theorem Offer.valid (h : Offer mem op) : op.number ≤ 1 ∧ validFd op.number op.fd := by
  cases h with
  | read => exact ⟨Nat.zero_le _, rfl⟩
  | write out =>
    cases out
    · exact ⟨Nat.le_refl _, Or.inl rfl⟩
    · exact ⟨Nat.le_refl _, Or.inr rfl⟩

theorem Offer.fits (h : Offer mem op) (ok : allowed op.number mem) (a : Answer op) :
    (pointer mem).toNat + a.input.length ≤ mem.pages * 65536 := by
  have size := a.bound
  rw [h.length] at size
  have bound : (pointer mem).toNat + (amount mem).toNat ≤ mem.pages*65536 := ok.1.2.1
  rw [a.size]
  split <;> omega

theorem Offer.shape {m : Wasm.Module} (h : Offer st.mem op) (ok : allowed op.number st.mem)
    (ready : Shape m st) (a : Answer op) : Shape m (afterIO st a) := by
  have eq : (afterIO st a).mem.pages = st.mem.pages := by cases op <;> rfl
  refine ⟨ready.distinct, ready.types, eq.symm ▸ ready.limit, ready.growth, ?_⟩
  intro i ge lt
  rw [eq] at ge
  have room := ok.1.1
  have inside := h.fits ok a
  change ((payload st.mem a.input op).write32 8 (countOf a.result)).bytes i = 0
  rw [write32_bytes_outside _ _ _ (.inr (by change 8 + 4 ≤ i; omega))]
  cases op with
  | read =>
    simp only [payload, Mem.writeBytes]
    rw [dite_eq_right (by omega)]
    exact ready.unused _ ge lt
  | write => exact ready.unused _ ge lt

#print axioms Offer.shape

end LeanExe.X86.StaticSum
