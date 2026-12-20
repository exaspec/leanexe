module

public import DirectX86.TypedAgain

/-! A successful source execution supplies the iteration bound. Each
fragment restores a typed stack and gives an actual machine path. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts : List ValueType} {p : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {lim : Depth} {ws : Words} {vs : List Value}

def repeatOp (p : Program) : Instruction := .loop 0 0 (p ++ [.br_if 0]) [] []

theorem Fragment.repeatRun (s : Fragment m im entry arity n body ps off ts p)
    (safe : ts.length ≤ s.floor) (result : s.out = .i32 :: ts)
    (room : ps.length+ts.length < n)
    (test : testOK (Copy.window arity body ps.length) s.last (ps.length+ts.length) (s.last+21) = true)
    (jump : jmpOK (Copy.window arity body ps.length) (s.last+16) off = true)
    (children : Ready m im e pos s.need lim) (fit : Fits ws ps.length ts vs)
    (limit : lim.allows fuel)
    (ends : execOne fuel m st (state ps ws vs) (repeatOp p) host ≠ .OutOfFuel) :
    ∃ us, Fits us ps.length ts vs ∧
      execOne fuel m st (state ps ws vs) (repeatOp p) host =
        .Fallthrough st (state ps us vs) ∧
      SegmentRun m im e pos entry arity ps.length n body (s.last+21) off s.need ws us lim := by
  induction fuel generalizing ws with
  | zero => simp [execOne.eq_def] at ends
  | succ f ih =>
    have down := Depth.down limit (Nat.le_succ _)
    rw [repeatOp, execOne_loop_succ] at ends ⊢
    have ok : exec f m st (state ps ws vs) (p ++ [.br_if 0]) host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    obtain ⟨us, x, value, inputs, eq, path⟩ := s.condition safe result children fit down ok
    have gate : Runs (Copy.window arity body ps.length) n s.last
        (if x = 0 then s.last+21 else s.last+16) us us := Runs.choose room value test
    rw [eq] at ends ⊢
    by_cases stop : x = 0
    · rw [ite_eq_left stop] at gate ⊢
      refine ⟨us, inputs, ?_, ?_⟩
      · simp [state]
      · intro X a b v w base bp low ptr balance start text ct bound reserve active
        refine (path ct bound reserve active).bind ?_
        exact fun _ _ next => next.chunk ct gate
    · rw [ite_eq_right stop] at gate ends ⊢
      have cont : execOne f m st (state ps us vs) (repeatOp p) host ≠ .OutOfFuel := by
        simpa only [repeatOp, state, List.drop_zero, List.take_zero, List.nil_append] using ends
      obtain ⟨zs, kept, final, rest⟩ := ih inputs down cont
      refine ⟨zs, kept, ?_, ?_⟩
      · simpa only [repeatOp, state, List.drop_zero, List.take_zero, List.nil_append] using final
      · intro X a b v w base bp low ptr balance start text ct bound reserve active
        refine (path ct bound reserve active).bind ?_
        intro c t next
        refine (next.chunk ct (gate.join (Runs.skip jump))).bind ?_
        exact fun _ _ back => rest ct bound reserve back

def Fragment.repeatIf (s : Fragment m im entry arity n body ps off ts p) :
    Option (Fragment m im entry arity n body ps off ts [repeatOp p]) :=
  let text := Copy.window arity body ps.length
  let slot := ps.length+ts.length
  if ok : ts.length ≤ s.floor ∧ s.out = .i32 :: ts ∧ slot < n ∧
      testOK text s.last slot (s.last+21) ∧ jmpOK text (s.last+16) off then
    some ⟨s.last+21, ts, ts.length, s.need,
      Flat.cons (Flat.loop (Flat.append s.packed (Flat.cons (Flat.breakIf 0) Flat.empty))) Flat.empty, by
        intro e pos lim children ws vs fit α fuel st host limit ends
        rw [exec] at ends
        have done : execOne fuel m st (state ps ws vs) (repeatOp p) host ≠ .OutOfFuel := by
          intro bad
          rw [bad] at ends
          exact ends rfl
        obtain ⟨us, kept, step, path⟩ :=
          s.repeatRun ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 children fit limit done
        refine ⟨us, vs, kept, .refl, ?_, path⟩
        rw [exec, step]
        simp only [exec]⟩
  else none

#print axioms Fragment.repeatRun
#print axioms Fragment.repeatIf

end LeanExe.X86.Native.Typed
