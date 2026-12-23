module

public import DirectX86.TypedRegion

/-! Check both native destinations of a conditional containing calls, retaining
the surrounding prefix and all its call reservations. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off idx count pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {t : ValueType}
    {ws : Words} {vs : List Value}

def Fragment.branch (count : Nat) (rs : List ValueType)
    (a : Fragment m im entry arity n body ps (off+16) ts p)
    (b : Fragment m im entry arity n body ps (a.last+5) ts q)
    (left : ts.length ≤ a.floor) (right : ts.length ≤ b.floor)
    (out : b.out = a.out) (size : a.out.length = count+ts.length)
    (room : ps.length+ts.length < n)
    (test : testOK (Copy.window arity body ps.length) off (ps.length+ts.length) (a.last+5) = true)
    (jump : jmpOK (Copy.window arity body ps.length) a.last b.last = true) :
    Fragment m im entry arity n body ps off (.i32 :: ts) [.iff 0 count p q [] rs] :=
  ⟨b.last, a.out, ts.length, a.need ++ b.need,
    Flat.cons (Flat.branch a.packed b.packed) Flat.empty, by
    intro e pos lim children ws vs fit α fuel st host limit ends
    cases fuel with
    | zero => simp [exec, execOne.eq_def] at ends
    | succ f =>
      have down := Depth.down limit (Nat.le_succ _)
      cases fit with
      | @cons _ _ v vs top tail =>
        let x := low32 (ws (ps.length+ts.length))
        have gate : Runs (Copy.window arity body ps.length) n off
            (if x = 0 then a.last+5 else off+16) ws ws := Runs.choose room top.clean.symm test
        rw [exec, ← top.read, execOne.eq_def] at ends ⊢
        by_cases c : x = 0
        · rw [ite_eq_left c] at gate
          have valid : Ready m im e pos b.need lim :=
            fun j f h => children j f (List.mem_append_right _ h)
          have more : exec f m st (state ps ws vs) q host ≠ .OutOfFuel := by
            intro bad
            unfold x at c
            simp only [state] at bad
            simp [state, decode, c, bad] at ends
          obtain ⟨us, ys, result, keep, eq, eval, path⟩ :=
            b.exit right (out ▸ size) valid tail down more
          rw [out] at result
          refine ⟨_, _, result, fun j l => (Holds.pop tail.length.ge j l).trans (keep j l), ?_, ?_⟩
          · unfold x at c
            simp only [state] at eval
            simp [state, decode, c, eval, eq, exec]
          · intro X r s v w base bp low ptr balance start text ct bound reserve active
            obtain ⟨book, cover, backed⟩ := reserve
            refine (active.chunk ct gate).bind ?_
            exact fun _ _ next => path ct bound
              ⟨book, fun j h => cover j (List.mem_append_right _ h), backed⟩ next
        · rw [ite_eq_right c] at gate
          have valid : Ready m im e pos a.need lim :=
            fun j f h => children j f (List.mem_append_left _ h)
          have more : exec f m st (state ps ws vs) p host ≠ .OutOfFuel := by
            intro bad
            unfold x at c
            simp only [state] at bad
            simp [state, decode, c, bad] at ends
          obtain ⟨us, ys, result, keep, eq, eval, path⟩ := a.exit left size valid tail down more
          refine ⟨_, _, result, fun j l => (Holds.pop tail.length.ge j l).trans (keep j l), ?_, ?_⟩
          · unfold x at c
            simp only [state] at eval
            simp [state, decode, c, eval, eq, exec]
          · intro X r s v w base bp low ptr balance start text ct bound reserve active
            obtain ⟨book, cover, backed⟩ := reserve
            refine (active.chunk ct gate).bind ?_
            intro r' v' next
            refine (path ct bound ⟨book, fun j h => cover j (List.mem_append_left _ h), backed⟩ next).bind ?_
            exact fun _ _ last => last.chunk ct (Runs.skip jump)⟩

#print axioms Fragment.branch

end LeanExe.X86.Native.Typed
