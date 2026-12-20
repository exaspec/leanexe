module

public import DirectX86.TypedEnclose

/-! Check both native destinations of a conditional containing calls, retaining
the surrounding prefix and all its call reservations. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off idx count pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts ds : List ValueType} {p q : Program} {t : ValueType}
    {ws : Words} {vs : List Value}

def Chain.branch (count : Nat) (rs : List ValueType)
    (a : Chain m im entry arity n body ps (off+16) ts p)
    (b : Chain m im entry arity n body ps (a.last+5) ts q)
    (left : ts.length ≤ a.floor) (right : ts.length ≤ b.floor)
    (out : b.out = a.out) (size : a.out.length = count+ts.length)
    (room : ps.length+ts.length < n)
    (test : testOK (Copy.window arity body ps.length) off (ps.length+ts.length) (a.last+5) = true)
    (jump : jmpOK (Copy.window arity body ps.length) a.last b.last = true) :
    Chain m im entry arity n body ps off (.i32 :: ts) [.iff 0 count p q [] rs] :=
  ⟨b.last, a.out, ts.length, a.need ++ b.need,
    Flat.cons (Flat.branch a.packed b.packed) Flat.empty, by
    intro e pos children ws vs fit
    cases fit with
    | @cons _ _ v vs top tail =>
      let x := low32 (ws (ps.length+ts.length))
      have gate : Runs (Copy.window arity body ps.length) n off
          (if x = 0 then a.last+5 else off+16) ws ws := Runs.choose room top.clean.symm test
      by_cases c : x = 0
      · rw [ite_eq_left c] at gate
        have valid : Children m im e pos b.need :=
          fun j f h => children j f (List.mem_append_right _ h)
        obtain ⟨us, ys, d, result, keep, eq, eval, path⟩ :=
          b.exit right (out ▸ size) valid tail
        rw [out] at result
        refine ⟨_, _, d+1, result, fun j l => (Holds.pop tail.length.ge j l).trans (keep j l), ?_, ?_⟩
        · intro α fuel st host rest
          specialize eval fuel st host
          simp only [state] at eval
          unfold x at c
          rw [List.singleton_append, exec, ← top.read, ← Nat.add_assoc fuel d 1, execOne.eq_def]
          simp only [state, decode, c, ne_eq, not_true_eq_false, ↓reduceIte, List.drop_zero, eval, eq]
        · intro X r s v w base bp low ptr balance start text ct bound reserve active
          obtain ⟨book, cover, backed⟩ := reserve
          refine (active.chunk ct gate).bind ?_
          exact fun _ _ next => path ct bound
            ⟨book, fun j h => cover j (List.mem_append_right _ h), backed⟩ next
      · rw [ite_eq_right c] at gate
        have valid : Children m im e pos a.need :=
          fun j f h => children j f (List.mem_append_left _ h)
        obtain ⟨us, ys, d, result, keep, eq, eval, path⟩ := a.exit left size valid tail
        refine ⟨_, _, d+1, result, fun j l => (Holds.pop tail.length.ge j l).trans (keep j l), ?_, ?_⟩
        · intro α fuel st host rest
          specialize eval fuel st host
          simp only [state] at eval
          unfold x at c
          rw [List.singleton_append, exec, ← top.read, ← Nat.add_assoc fuel d 1, execOne.eq_def]
          simp only [state, decode, c, ne_eq, not_false_eq_true, ↓reduceIte, List.drop_zero, eval, eq]
        · intro X r s v w base bp low ptr balance start text ct bound reserve active
          obtain ⟨book, cover, backed⟩ := reserve
          refine (active.chunk ct gate).bind ?_
          intro r' v' next
          refine (path ct bound ⟨book, fun j h => cover j (List.mem_append_left _ h), backed⟩ next).bind ?_
          exact fun _ _ last => last.chunk ct (Runs.skip jump)⟩

#print axioms Chain.branch

end LeanExe.X86.Native.Typed
