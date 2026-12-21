module

public import DirectX86.ImportProof
public import Interpreter.Wasm.Semantics

/-! Match the call delivered to the native dispatch callback to the
corresponding host invocation in Talos. The callback implementation is
the continuation, outside the verified stub. -/

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Dispatch
open Wasm

theorem Reaches.mono {X : Setting} {P Q : IntRegs → MachineView → Prop}
    {n : Nat} {a : IntRegs} {v : MachineView} (h : Reaches X P n a v)
    (k : ∀ b w, P b w → Q b w) : Reaches X Q n a v := by
  induction n generalizing a v with
  | zero => exact k _ _ h
  | succ n ih =>
    obtain ⟨bytes, i, next, fetches, computes⟩ := h
    refine ⟨bytes, i, next, fetches, fun _ _ _ plain restarts r o atReg =>
      (computes _ _ _ plain restarts r o atReg).mono ?_⟩
    rintro _ _ _ ⟨saved, b, same, later⟩
    exact ⟨saved, b, same, ih later⟩

/-- Slots always occupy eight bytes. High bits are immaterial for a
32-bit value, and NaN payloads and signed zero are kept as raw bits. -/
def Represents (word : U64) : Value → Prop
  | .i32 v | .f32 v => word.setWidth 32 = v.toBitVec
  | .i64 v | .f64 v => word = v.toBitVec
  | _ => False

def VectorAt (X : Setting) (v : MachineView) (ptr : U64) (args : List Value) : Prop :=
  ptr.toNat + 8 * args.length ≤ 2 ^ 47 ∧
    ∀ i arg, args[i]? = some arg → ∃ w : U64, Represents w arg ∧
      PointsTo v.kernel.space X.footprint v.mem .read (ptr.toNat + 8 * i) w.toBytes

def resume {α} (decl : ImportDecl) (rest : List Value) : HostResult α → Wasm.Result α
  | .Return vs st => .Success (vs.take decl.results.length ++ rest) st
  | .Trap st msg => .Trap st msg
  | .Throw st tag args => .Thrown tag args st

theorem import_run {α} {m : Module} {i : Nat} {decl : ImportDecl} {env : HostEnv α}
    {host : HostFn α} {args : List Value} (imp : m.imports[i]? = some decl)
    (resolved : env.funcs[i]? = some host) (arity : args.length = decl.params.length)
    (fuel : Nat) (st : Wasm.Store α) (rest : List Value) :
    Wasm.run fuel m i st (args.reverse ++ rest) env = resume decl rest (host.invoke st args) := by
  unfold Wasm.run
  rw [imp, resolved]
  have len : args.reverse.length = decl.params.length := by simpa
  simp only [← len, List.take_left, List.drop_left, List.reverse_reverse]
  cases host.invoke st args <;> rfl

/-- The caller supplies the vector, callback pointer and resolved host.
The actual third argument selects the same declaration and host function
that Talos invokes. The caller's remaining operand stack is arbitrary. -/
def Transfers (m : Module) (i : Nat) (bytes : List Byte) : Prop :=
  ∀ {α} (env : HostEnv α) (st : Wasm.Store α) (decl : ImportDecl) (host : HostFn α)
    (args rest : List Value) (X : Setting) (v : MachineView) (a : IntRegs) (start : Nat) (fn : U64),
    m.imports[i]? = some decl → env.funcs[i]? = some host → args.length = decl.params.length →
    VectorAt X v (a.gpr.get .rsi) args →
    a.rip = pc start 0 → start + 22 < 2 ^ 47 →
    PointsTo v.kernel.space X.footprint v.mem .execute start bytes →
    (a.gpr.get .rdi).toNat + 48 ≤ 2 ^ 47 → (a.gpr.get .rdi).toNat % 8 = 0 →
    PointsTo v.kernel.space X.footprint v.mem .read ((a.gpr.get .rdi).toNat + 40) fn.toBytes →
    fn.toNat < 2 ^ 47 → fn ≠ 0 →
    Reaches X (fun b w =>
      let idx := (b.gpr.get .rdx).toNat
      w = v ∧ b.rip = fn ∧ b.gpr.get .rdi = a.gpr.get .rdi ∧ b.gpr.get .rsp = a.gpr.get .rsp ∧
      b.gpr.get .rsi = a.gpr.get .rsi ∧ VectorAt X w (b.gpr.get .rsi) args ∧ idx = i ∧
      m.imports[idx]? = some decl ∧ env.funcs[idx]? = some host ∧
      ∀ fuel, Wasm.run fuel m i st (args.reverse ++ rest) env =
        resume decl rest (host.invoke st args)) 5 a v

theorem Handles.transfers {m : Module} {i : Nat} {bytes : List Byte}
    (h : Handles i bytes) (bound : i < 2^32) : Transfers m i bytes := by
  intro α env st decl host args rest X v a start fn imp resolved arity vec rip low code fits
    aligned held valid nonnull
  have run := h X v a start fn 0 rip low code fits aligned held valid
    (fun eq => (nonnull eq).elim)
  rw [ite_eq_right nonnull] at run
  refine run.mono fun b w done => ?_
  simp only [Result, ite_eq_right nonnull] at done
  obtain ⟨rfl, _, toHost, gpr⟩ := done
  have index : (b.gpr.get .rdx).toNat = i := by
    simp [gpr, Table.get_set, Bits.ofNat]
    omega
  simp only [index, imp, resolved, toHost]
  simp [gpr, Table.get_set, vec, import_run imp resolved arity]

#print axioms Handles.transfers

end LeanExe.X86.Dispatch

namespace LeanExe.X86.Native

/-- Every import in a successful object compilation delivers the call for
that source index, when entered with a matching host and argument vector. -/
theorem Object.compiled_transfers {src obj : ByteArray} {m : Wasm.Module}
    (hd : Wasm.Encoding.decode src = .ok m) (hc : compileObject src = .ok obj) :
    ∃ image, compile m = .ok image ∧
      let text := (obj.data.toList.drop 64).take image.code.size
      ∀ i, i < m.imports.length →
        image.entries[i]? = some (22 * i) ∧
        Dispatch.Transfers m i (((text.drop (22 * i)).take 22).map UInt8.toBitVec) := by
  obtain ⟨image, _, hi, _, _, all⟩ := compiled_imports hd hc
  refine ⟨image, hi, fun i lt => ?_⟩
  obtain ⟨entry, run⟩ := all i lt
  have ok := compile_imports hi i lt
  simp only [Image.importOK, dispatchOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨entry, run.transfers ok.2.1.1.1⟩

#print axioms Object.compiled_transfers

end LeanExe.X86.Native
