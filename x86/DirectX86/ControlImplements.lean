module

public import DirectX86.ControlStorage

/-! Eliminate the internal choice of proof at the ABI boundary. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}

theorem Execution.implements (h : Execution m im.code im.entries e pos i fn) :
    Implements m im e pos i fn .temporaries := by
  obtain ⟨off, here, _, _, reject, execute⟩ := h
  refine ⟨off, here, reject, ?_⟩
  intro α st host fuel args y success X a v base count sp bp low p q balance caller scratch
    setup space _ _ _ policy paid room nonempty
  obtain ⟨tmp, temp⟩ := space
  have bigger := run_fuel_mono (Nat.le_succ fuel)
    (show run fuel m (m.imports.length+i) st (arguments fn.numParams args).reverse host ≠
      .OutOfFuel by rw [success]; simp)
  exact execute (bigger.trans success) setup temp policy paid room nonempty

theorem OutOfLine.implements (h : OutOfLine m im e pos i fn) :
    Implements m im e pos i fn .direct := by
  obtain ⟨off, j, target, child, here, _, dest, _, call, reject, execute⟩ := h
  refine ⟨off, here, reject, ?_⟩
  intro α st host fuel args y success X a v base count sp bp low p q balance caller scratch
    setup space below _ vec policy _ room nonempty
  obtain ⟨paid, inner, saves, tmp, childFrame⟩ := space j target call dest
  obtain ⟨z, result, _, path⟩ := execute args
  have source : Control.Yields m (m.imports.length+i) fn.numParams args y :=
    ⟨α, host, st, fuel, trivial, success⟩
  rw [source.agrees result]
  exact path setup childFrame below vec policy paid room nonempty

theorem ManyCalls.implements (h : ManyCalls m im e pos i fn) :
    Implements m im e pos i fn (.descendants fn.body (fun _ => .unlimited)) := by
  obtain ⟨off, here, reject, execute⟩ := h
  refine ⟨off, here, reject, ?_⟩
  intro α st host fuel args y success X a v base count sp bp low p q balance caller scratch
    setup space below depth vec policy paid room nonempty
  obtain ⟨z, result, _, path⟩ := execute args
  have source : Control.Yields m (m.imports.length+i) fn.numParams args y :=
    ⟨α, host, st, fuel, trivial, success⟩
  rw [source.agrees result]
  exact path setup space below depth vec policy paid room nonempty

theorem MovingCalls.implements {bound : Nat → Control.Depth}
    (h : ∀ fuel, MovingCalls m im e pos i fn (bound fuel))
    (allows : ∀ fuel, (bound fuel).allows fuel) :
    Implements m im e pos i fn (.descendants (Control.sites fn) bound) := by
  obtain ⟨off, here, reject, _⟩ := h 0
  refine ⟨off, here, reject, ?_⟩
  intro α st host fuel args y success
  obtain ⟨entry, next, _, path⟩ := h fuel
  have same := Option.some.inj (next.symm.trans here)
  subst entry
  intro X a v base count sp bp low p q balance caller scratch setup space below depth vec
    policy paid room nonempty
  exact path (args := args) (allows fuel) success setup space below depth vec policy paid room nonempty

private theorem agrees {α : Type} {st : Store α} {host : HostEnv α} {fuel depth : Nat}
    {args : Words} {z : Value} {y : UInt64}
    (success : Invocation .typed m (m.imports.length+i) fn st host fuel args y)
    (eval : Typed.Source m i fn args z depth) : y = Typed.bits z := by
  obtain ⟨val, rfl, result⟩ := success
  have enough := run_fuel_mono (show fuel ≤ fuel+depth+1 by omega)
    (show run fuel m (m.imports.length+i) st (Typed.params fn.params args).reverse host ≠
      .OutOfFuel by rw [result]; simp)
  have exactRun := eval fuel st host []
  rw [List.append_nil] at exactRun
  have eq : val = z := (List.cons.inj (Result.Success.inj
    ((enough.trans result).symm.trans exactRun)).1).1
  rw [eq]

theorem scalar_implements (h : Typed.Call m im e pos i fn) :
    Implements m im e pos i fn .scalar .typed := by
  obtain ⟨off, _, entry, _, _, reject, runAll⟩ := h
  refine ⟨off, entry, reject, ?_⟩
  intro α st host fuel args y success X a v base count sp bp low p q balance caller scratch
    setup space _ _ _ policy paid room nonempty
  obtain ⟨z, depth, _, eval, path⟩ := runAll args
  have eq := agrees success eval
  change low = bp at space
  rw [space, eq]
  exact path setup policy paid room nonempty

theorem nested_implements (h : Typed.Nested m im e pos i fn) :
    Implements m im e pos i fn (.descendants (fn.body ++ Control.sites fn) (fun _ => .unlimited)) .typed := by
  obtain ⟨off, _, entry, _, _, reject, runAll⟩ := h
  refine ⟨off, entry, reject, ?_⟩
  intro α st host fuel args y success X a v base count sp bp low p q balance caller scratch
    setup space below limit vec policy paid room nonempty
  obtain ⟨z, depth, _, eval, path⟩ := runAll args
  have eq := agrees success eval
  rw [eq]
  exact path setup space below limit vec policy paid room nonempty

theorem bounded_implements {bound : Nat → Control.Depth}
    (h : ∀ fuel, Typed.OnSuccess m im e pos i fn (bound fuel))
    (allows : ∀ fuel, (bound fuel).allows fuel) :
    Implements m im e pos i fn (.descendants (fn.body ++ Control.sites fn) bound) .typed := by
  obtain ⟨off, here, reject, _⟩ := h 0
  refine ⟨off, here, reject, ?_⟩
  intro α st host fuel args y success
  obtain ⟨entry, next, _, runAll⟩ := h fuel
  have same := Option.some.inj (next.symm.trans here)
  subst entry
  intro X a v base count sp bp low p q balance caller scratch
    setup space below limit vec policy paid room nonempty
  obtain ⟨val, rfl, result⟩ := success
  exact runAll (args := args) (allows fuel) result setup space below limit vec policy paid room nonempty

theorem loops_implements (h : Typed.OnSuccess m im e pos i fn) :
    Implements m im e pos i fn (.descendants (fn.body ++ Control.sites fn)
      (fun _ => .unlimited)) .typed :=
  bounded_implements (fun _ => h) (fun _ => trivial)

theorem implements_of_contract (h : im.contract m e pos i fn) :
    Implements m im e pos i fn (storage m im i fn) (convention m im i fn) := by
  unfold Image.contract at h
  unfold storage convention
  split at h
  · rename_i typed
    rw [ite_eq_left typed, ite_eq_left typed]
    by_cases bounded : Typed.needsDepth m fn = true
    · rw [ite_eq_left bounded] at h ⊢
      exact bounded_implements h (fun _ => Nat.le_refl _)
    rw [ite_eq_right bounded] at h ⊢
    by_cases jump : Typed.transfers fn = true
    · rw [ite_eq_left jump] at h
      rw [ite_eq_left (Bool.or_eq_true_iff.mpr (.inl jump))]
      exact loops_implements h
    rw [ite_eq_right jump] at h
    rw [Bool.eq_false_iff.mpr jump, Bool.false_or]
    split at h
    · rw [ite_eq_left (by assumption)]
      exact nested_implements h
    · rw [ite_eq_right (by assumption)]
      exact scalar_implements h
  rename_i words
  rw [ite_eq_right words, ite_eq_right words]
  split at h
  · rename_i yes
    rw [ite_eq_left yes]
    exact MovingCalls.implements h (fun _ => Nat.le_refl _)
  rename_i no
  rw [ite_eq_right no]
  split at h
  · rename_i yes
    rw [ite_eq_left yes]
    exact MovingCalls.implements (fun _ => h) (fun _ => trivial)
  rename_i plain
  rw [ite_eq_right plain]
  split at h
  · rename_i nested
    rw [ite_eq_left nested]
    split at h
    · rename_i many
      rw [ite_eq_left many]
      exact h.implements
    · rename_i one
      rw [ite_eq_right one]
      exact h.implements
  · rename_i single
    rw [ite_eq_right single]
    exact h.implements

#print axioms Execution.implements
#print axioms OutOfLine.implements
#print axioms ManyCalls.implements
#print axioms MovingCalls.implements
#print axioms scalar_implements
#print axioms bounded_implements
#print axioms implements_of_contract

end LeanExe.X86.Link
