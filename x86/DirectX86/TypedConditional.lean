module

public import DirectX86.TypedJump

/-! A false conditional transfer pops only the flag. A true one also moves the label result. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {ws us : Words} {vs ys : List Value} {lim : Depth}
    {t : ValueType} {ls : List Mark} {pcs : List Nat} {floor stop last pc : Nat}

theorem runsPath (steps : Runs (Copy.window arity body ps.length) n off pc ws us) :
    SegmentRun m im e pos entry arity ps.length n body pc off p ws us lim := by
  intro X a b x w base bp low ptr balance start text ct _ _ active
  exact active.chunk ct steps

def Passage.leaveIf {j : Nat} {l : Mark} (found : ls[j]? = some l)
    (plan : Relocate ps ts l) (safe : floor ≤ ts.length) (room : ps.length+ts.length < n)
    (test : testOK (Copy.window arity body ps.length) off (ps.length+ts.length)
      (off+21+plan.move.width) = true) :
    Passage m im entry arity n body ps t stop ls floor off (.i32 :: ts) [.br_if j] :=
  ⟨off+21+plan.move.width, some ts, [], fun pcs =>
    transferOK (Copy.window arity body ps.length) n (off+16) (pcs[j]?.getD 0) plan.move,
    Flat.cons (Flat.breakIf j) Flat.empty, by
    intro pcs ok shallow e pos lim _ ws vs fit α fuel st host _ ends
    cases fuel with
    | zero => exact False.elim (ends (by rw [exec, execOne.eq_def]))
    | succ f =>
      cases fit with
      | @cons _ _ v xs top tail =>
        let x := low32 (ws (ps.length+ts.length))
        have gate : Runs (Copy.window arity body ps.length) n off
            (if x = 0 then off+21+plan.move.width else off+16) ws ws :=
          Runs.choose room top.clean.symm test
        have keep : Holds floor (v :: xs) xs := Holds.pop (tail.length.symm ▸ safe)
        by_cases z : x = 0
        · rw [ite_eq_left z] at gate
          refine ⟨ws, _, .Fallthrough st (state ps ws xs), ?_, .done rfl rfl tail keep, runsPath gate⟩
          unfold x at z
          rw [exec, ← top.read, execOne.eq_def]
          simp [state, decode, z, exec]
        · rw [ite_eq_right z] at gate
          have jump : Escape st ps t stop ls pcs xs (plan.move.apply ws) (pcs[j]?.getD 0)
              (.Break j st (state ps (plan.move.apply ws) xs)) := .br found rfl (plan.stack tail)
          refine ⟨_, _, _, ?_, .jump (jump.before shallow keep),
            SegmentRun.thenRun (runsPath gate) (jumpPath ok)⟩
          unfold x at z
          rw [exec, ← top.read, execOne.eq_def]
          simp [state, decode, plan.params]⟩

#print axioms Passage.leaveIf

end LeanExe.X86.Native.Typed
