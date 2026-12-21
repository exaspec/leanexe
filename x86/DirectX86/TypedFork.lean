module

public import DirectX86.TypedLand

/-! The first arm jumps over the alternative on fallthrough only. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {ws us : Words} {vs ys : List Value} {lim : Depth}
    {t : ValueType} {ls : List Mark} {pcs : List Nat} {floor stop last pc : Nat}

def Passage.skip (a : Passage m im entry arity n body ps t stop ls floor off ts p)
    (jmp : jmpOK (Copy.window arity body ps.length) a.last last = true) :
    Passage m im entry arity n body ps t stop ls floor off ts p :=
  ⟨last, a.out, a.need, a.check, a.packed, by
    intro pcs ok shallow e pos lim children ws vs fit α fuel st host limit ends
    obtain ⟨us, dst, c, eval, result, path⟩ := a.run ok shallow children fit limit ends
    cases result with
    | jump edge => exact ⟨_, _, _, eval, .jump edge, path⟩
    | done dest shape stack keep =>
      subst dst
      exact ⟨_, _, _, eval, .done rfl shape stack keep,
        SegmentRun.thenRun path (runsPath (Runs.skip jmp))⟩⟩

theorem branchExec {rs : List ValueType} {count : Nat} {x : UInt32} :
    exec (fuel+1) m st (state ps ws (.i32 x :: vs)) [.iff 0 count p q [] rs] host =
    exec (fuel+1) m st (state ps ws vs) [.block 0 count (if x = 0 then q else p) [] rs] host := by
  rw [exec, exec, execOne.eq_def, execOne.eq_def]
  by_cases h : x = 0 <;> simp [state, h]

def Passage.fork {rs : List ValueType} {count : Nat}
    (a : Passage m im entry arity n body ps t stop (⟨ts,rs.reverse⟩ :: ls) ts.length (off+16) ts p)
    (b : Passage m im entry arity n body ps t stop (⟨ts,rs.reverse⟩ :: ls) ts.length (a.last+5) ts q)
    (safe : floor ≤ ts.length) (left : Matches a.out (rs.reverse ++ ts))
    (right : Matches b.out (rs.reverse ++ ts)) (size : count = rs.length)
    (room : ps.length+ts.length < n)
    (test : testOK (Copy.window arity body ps.length) off (ps.length+ts.length) (a.last+5) = true)
    (jmp : jmpOK (Copy.window arity body ps.length) a.last b.last = true) :
    Passage m im entry arity n body ps t stop ls floor off (.i32 :: ts) [.iff 0 count p q [] rs] :=
  ⟨b.last, some (rs.reverse ++ ts), a.need ++ b.need,
    fun pcs => a.check (b.last :: pcs) && b.check (b.last :: pcs),
    Flat.cons (Flat.branch a.packed b.packed) Flat.empty, by
    intro pcs ok shallow e pos lim children ws vs fit α fuel st host limit ends
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    cases fuel with
    | zero => exact False.elim (ends (by rw [exec, execOne.eq_def]))
    | succ f =>
      cases fit with
      | @cons _ _ v xs top tail =>
        let x := low32 (ws (ps.length+ts.length))
        have gate : Runs (Copy.window arity body ps.length) n off
            (if x = 0 then a.last+5 else off+16) ws ws := Runs.choose room top.clean.symm test
        have keep : Holds floor (v :: xs) xs := Holds.pop (tail.length.symm ▸ safe)
        have value : v = .i32 x := top.read.symm
        subst v
        rw [branchExec] at ends ⊢
        by_cases z : x = 0
        · rw [ite_eq_left z] at ends gate ⊢
          have valid : Ready m im e pos b.need lim :=
            fun j f h => children j f (List.mem_append_right _ h)
          obtain ⟨_, _, _, eval, land, path⟩ :=
            (b.block safe right size).run (pcs := pcs) no shallow valid tail limit ends
          exact ⟨_, _, _, eval, land.before shallow keep, SegmentRun.thenRun (runsPath gate)
            (SegmentRun.subset path (fun i h => List.mem_append_right _ h))⟩
        · rw [ite_eq_right z] at ends gate ⊢
          have valid : Ready m im e pos a.need lim :=
            fun j f h => children j f (List.mem_append_left _ h)
          obtain ⟨_, _, _, eval, land, path⟩ :=
            ((a.skip jmp).block safe left size).run (pcs := pcs) yes shallow valid tail limit ends
          exact ⟨_, _, _, eval, land.before shallow keep, SegmentRun.thenRun (runsPath gate)
            (SegmentRun.subset path (fun i h => List.mem_append_left _ h))⟩⟩

#print axioms Passage.skip
#print axioms Passage.fork

end LeanExe.X86.Native.Typed
