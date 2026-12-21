module

public import DirectX86.SysInvoke

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

open Wasm Verified.Wasi Verified.Wasi.OracleHost

variable {sys : System} {X : Setting} {s : Site} {im : Native.Image} {m : Wasm.Module}
    {x : Machine} {st : Store Guest} {args : List Value} {idx : Nat} {d : ImportDecl}
    {f : HostFn Guest}

theorem unpack {args : List Value} {ts : List ValueType} (h : typed args (.i32 :: ts)) :
    ∃ v rest, args = .i32 v :: rest ∧ typed rest ts := by
  cases args with
  | nil => contradiction
  | cons v rest =>
    change hasType v .i32 ∧ typed rest ts at h
    cases v <;> try exact False.elim h.1
    exact ⟨_, _, rfl, h.2⟩

theorem unpackIO (h : typed args ABI.transferType.params) :
    ∃ fd x y z, args = packet fd x y z := by
  obtain ⟨fd, _, rfl, h₁⟩ := unpack h
  obtain ⟨x, _, rfl, h₂⟩ := unpack h₁
  obtain ⟨y, _, rfl, h₃⟩ := unpack h₂
  obtain ⟨z, tail, rfl, h₄⟩ := unpack h₃
  have eq : tail = [] := List.eq_nil_of_length_eq_zero h₄.length
  exact ⟨fd, x, y, z, by rw [eq]⟩

theorem requestCase (decl : ABI.imports[idx]? = some d)
    (fn : sys.env.funcs[idx]? = some f) (typedArgs : typed args d.params) (st : Store Guest) :
    RequestCase sys st idx args (f.invoke st args) := by
  have len := (List.getElem?_eq_some_iff.mp decl).1
  change idx < 3 at len
  obtain rfl|rfl|rfl : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
  all_goals cases decl; cases fn
  · obtain ⟨_, _, _, _, rfl⟩ := unpackIO typedArgs
    exact readCase sys st _ _ _ _
  · obtain ⟨_, _, _, _, rfl⟩ := unpackIO typedArgs
    exact writeCase sys st _ _ _ _
  · obtain ⟨n, tail, rfl, typedTail⟩ := unpack typedArgs
    have eq : tail = [] := List.eq_nil_of_length_eq_zero typedTail.length
    subst tail
    exact .exit n

theorem System.resolved (sys : System) (imports : m.imports = ABI.imports) :
    (sys.host X).resolved m := by
  intro i d decl
  rw [imports] at decl
  have len : i < sys.env.funcs.length := (List.getElem?_eq_some_iff.mp decl).1
  have found := List.getElem?_eq_getElem len
  refine ⟨_, found, ?_⟩
  intro st args ty valid _
  have rule := requestCase (sys := sys) decl found ty st
  generalize sys.env.funcs[i].invoke st args = result at rule ⊢
  cases rule with
  | invalid | bounds => exact ⟨valid, trivial⟩
  | io offer ok =>
    refine ⟨?_, offer.shape ok valid _, trivial⟩
    have which := offer.valid.1
    obtain zero|one : _ = 0 ∨ _ = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp which
    · rw [zero] at decl
      cases decl
      exact ⟨trivial, trivial⟩
    · rw [one] at decl
      cases decl
      exact ⟨trivial, trivial⟩
  | exit code =>
    exact ⟨⟨valid.distinct, valid.types, valid.limit, valid.growth, valid.unused⟩, trivial⟩

theorem dispatchCase {r : Request Guest} (imports : m.imports = ABI.imports)
    (call : DispatchAt m im X s (sys.host X) r x f) :
    RequestCase sys r.store r.index r.args (f.invoke r.store r.args) := by
  have decl := List.getElem?_eq_getElem call.imported
  have args := Prepared.importArgs (x := x) call.ready.1 decl
  exact requestCase (imports ▸ decl) call.function args r.store

#print axioms System.resolved
#print axioms dispatchCase

end LeanExe.X86.StaticSum
