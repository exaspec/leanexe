module

public import DirectX86.TypedStack

/-! Each checked fragment supplies a continuation on the typed Wasm
stack and a path across the actual instructions at the same time. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

def state (ps : List ValueType) (ws : Words) (vs : List Value) : Locals :=
  ⟨params ps ws, [], vs⟩

def Runs (text : List Byte) (n off last : Nat) (ws us : Words) : Prop :=
  ∀ {X : Setting} {base : Nat} {sp : U64} {a : IntRegs} {v : MachineView},
    At X base text sp n ws off a v → Path X (Arrived X base text sp n us last a v) a v

def Span (text : List Byte) (ps : List ValueType) (n off last : Nat)
    (ts ds : List ValueType) (p : Program) : Prop :=
  ∀ {ws vs}, Fits ws ps.length ts vs → ∃ us ys, Fits us ps.length ds ys ∧
    (∀ {α : Type} (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α) (q : Program),
      exec (fuel+1) m st (state ps ws vs) (p ++ q) host =
        exec (fuel+1) m st (state ps us ys) q host) ∧
    Runs text n off last ws us

variable {ws us xs : Words} {n off mid last : Nat} {text : List Byte}
    {ps ts ds rs : List ValueType} {p q : Program} {op : Instruction}

theorem Runs.refl : Runs text n off off ws ws := by
  intro X base sp a v start
  exact .done ⟨start, fun _ _ _ => rfl, .refl⟩

theorem Runs.join (first : Runs text n off mid ws us) (next : Runs text n mid last us xs) :
    Runs text n off last ws xs := by
  intro X base sp a v start
  refine (first start).bind ?_
  rintro b w ⟨pc, regs, before⟩
  refine (next pc).bind ?_
  rintro c z ⟨here, kept, writes⟩
  exact .done ⟨here, regs.trans kept, before.trans writes⟩

theorem Span.empty : Span text ps n off off ts ts [] :=
  fun {_ _} valid => ⟨_, _, valid, fun _ _ _ _ _ => rfl, Runs.refl⟩

theorem Span.one (step : ∀ {ws vs}, Fits ws ps.length ts vs →
    ∃ us ys, Fits us ps.length ds ys ∧
      (∀ {α : Type} (fuel : Nat) (m : Module) (st : Store α) (host : HostEnv α),
        execOne (fuel+1) m st (state ps ws vs) op host =
          .Fallthrough st (state ps us ys)) ∧ Runs text n off last ws us) :
    Span text ps n off last ts ds [op] := by
  intro ws vs valid
  obtain ⟨us, ys, fits, eval, path⟩ := step valid
  refine ⟨us, ys, fits, ?_, path⟩
  intro α fuel m st host q
  rw [List.singleton_append, exec, eval]

theorem Span.append (pre : Span text ps n off mid ts ds p)
    (post : Span text ps n mid last ds rs q) :
    Span text ps n off last ts rs (p ++ q) := by
  intro ws vs valid
  obtain ⟨us, ys, ok, eval, a⟩ := pre valid
  obtain ⟨xs, zs, fit, run, b⟩ := post ok
  refine ⟨xs, zs, fit, ?_, a.join b⟩
  intro α fuel m st host rest
  rw [List.append_assoc, eval, run]

#print axioms Span.one
#print axioms Span.append

end LeanExe.X86.Native.Typed
