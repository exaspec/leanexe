module

public import DirectX86.CallerCells
public import LeanExe.ProofKit.CallRemainder

/-! Put the verified result back in a caller with an arbitrary operand
stack tail and source continuation. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch Wasm

def WordResult (m : Wasm.Module) (idx k : Nat) (words : Words) (y : UInt64) : Prop :=
  ∃ extra : Nat, ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : HostEnv α),
    Wasm.run (fuel+extra+1) m idx st (arguments k words).reverse host = .Success [.i64 y] st

def Continues (m : Wasm.Module) (idx k : Nat) (words : Words) (y : UInt64) : Prop :=
  ∃ extra : Nat, ∀ {α : Type} (fuel : Nat) (st : Wasm.Store α) (host : HostEnv α)
    (inputs locals rest : List Value) (suffix : Program),
    Wasm.exec (fuel+extra+2) m st ⟨inputs, locals, (arguments k words).reverse ++ rest⟩
      (.call idx :: suffix) host =
    Wasm.exec (fuel+extra+2) m st ⟨inputs, locals, .i64 y :: rest⟩ suffix host

theorem WordResult.continues {m : Wasm.Module} {idx k : Nat} {words : Words} {y : UInt64}
    {fn : Wasm.Function} (h : WordResult m idx k words y)
    (internal : m.imports[idx]? = none)
    (atFn : m.funcs[idx - m.imports.length]? = some fn)
    (count : fn.numParams = k) : Continues m idx k words y := by
  obtain ⟨extra, correct⟩ := h
  refine ⟨extra, ?_⟩
  intro α fuel st host inputs locals rest suffix
  have run := Wasm.run_append_of_success internal atFn (by simp [arguments, count])
    (correct fuel st host) rest
  rw [Wasm.exec]
  simp only [execOne.eq_def, run, List.singleton_append]

theorem register_arguments (k : Nat) (words : Words) :
    params (Register.args k words) = arguments k words := by
  apply List.ext_getElem
  · simp [params, arguments]
  · intro i hi _
    simp [params, Register.args, arguments]

structure CallerFrame (X : Setting) (a : IntRegs) (v : MachineView) (start n slot m : Nat)
    (code : List Byte) (ws : Words) (p low : U64) : Prop where
  old : Cells X start code (a.gpr.get .rsp) n ws v
  fits : slot + m ≤ n
  space : 0 < m
  text : start + code.length ≤ low.toNat
  field : start + code.length ≤ p.toNat
  disjoint : p.toNat+8 ≤ (a.gpr.get .rsp).toNat ∨
    (a.gpr.get .rsp).toNat + 8*n ≤ p.toNat

def Continued (X : Setting) (a : IntRegs) (v : MachineView) (next p balance low : U64)
    (start n slot m : Nat) (code : List Byte) (ws : Words)
    (mod : Wasm.Module) (idx k : Nat) (b : IntRegs) (w : MachineView) : Prop :=
  ∃ y, Returned X a v next p (addr (a.gpr.get .rsp) slot) balance low m (fromSlot ws slot) y b w ∧
    Cells X start code (b.gpr.get .rsp) n (put ws slot y) w ∧
    Continues mod idx k (fromSlot ws slot) y

theorem continueCall {X : Setting} {a : IntRegs} {v : MachineView}
    {next p balance low : U64} {m n start slot k steps idx : Nat} {ws : Words} {code : List Byte}
    {mod : Wasm.Module} {fn : Wasm.Function}
    (run : Reaches X (fun b w => ∃ y, Returned X a v next p (addr (a.gpr.get .rsp) slot)
      balance low m (fromSlot ws slot) y b w ∧ WordResult mod idx k (fromSlot ws slot) y)
      steps a v)
    (internal : mod.imports[idx]? = none)
    (atFn : mod.funcs[idx - mod.imports.length]? = some fn)
    (count : fn.numParams = k)
    (caller : CallerFrame X a v start n slot m code ws p low) :
    Reaches X (Continued X a v next p balance low start n slot m code ws mod idx k) steps a v := by
  obtain ⟨old, fits, space, text, field, disjoint⟩ := caller
  refine run.mono ?_
  rintro b w ⟨y, returned, source⟩
  exact ⟨y, returned, returned.frame old (by omega) space text field disjoint,
    source.continues internal atFn count⟩

#print axioms register_arguments
#print axioms WordResult.continues
#print axioms continueCall

end LeanExe.X86.Link
