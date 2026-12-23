module

public import DirectX86.TypedCycle

/-! Lift successful typed executions, including native back edges, to
the reservation and postcondition for a linked scalar entry. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {e : Disk} {pos i : Nat} {fn : Function}

def OnSuccess (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) (lim : Depth := .unlimited) : Prop :=
  let idx := m.imports.length+i
  let stop := im.entries[idx+1]?.getD im.code.size
  ∃ off, im.entries[idx]? = some off ∧
    let size := readWord im.code (off+34)
    let charge := readWord im.code (off+1)
    RejectsLinked e (pos+off) (stop-off) size charge ∧
    ∀ {α : Type} {st : Store α} {host : HostEnv α} {fuel : Nat} {args : Words} {v : Value},
      lim.allows fuel →
      run fuel m idx st (params fn.params args).reverse host = .Success [v] st →
      Delivers m im e pos i fn off args (bits v) lim

theorem AtDepth.onSuccess {lim : Depth} (h : AtDepth m im e pos i fn lim) :
    OnSuccess m im e pos i fn lim := by
  obtain ⟨off, _, entry, _, reject, exec⟩ := h
  refine ⟨off, entry, reject, ?_⟩
  intro α st host fuel args v limit source
  have done : run fuel m (m.imports.length+i) st ((params fn.params args).reverse ++ []) host ≠
      .OutOfFuel := by rw [List.append_nil, source]; simp
  obtain ⟨w, _, actual, path⟩ := exec limit done
  rw [List.append_nil, source] at actual
  have same := (List.cons.inj (Result.Success.inj actual).1).1
  subst w
  exact @path

theorem loops_ok (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) (ok : loops m im i fn = true) :
    OnSuccess m im e pos i fn := by
  obtain ⟨found, valid⟩ := Bool.and_eq_true_iff.mp ok
  have children := children_of (rounds_ok image same _) valid
  exact ((Option.get _ found).atDepth image same lookup children.ready).onSuccess

#print axioms AtDepth.onSuccess
#print axioms loops_ok

end LeanExe.X86.Native.Typed
