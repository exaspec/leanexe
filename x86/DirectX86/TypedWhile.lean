module

public import DirectX86.TypedRepeat

/-! A successful source execution supplies the iteration bound. Each
fragment restores a typed stack and gives an actual machine path. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch LeanExe.X86.Native.Control

variable {m : Module} {im : Native.Image} {entry arity n off pos : Nat} {e : Disk}
    {body : List UInt8} {ps ts : List ValueType} {p g : Program} {α : Type} {st : Store α}
    {host : HostEnv α} {fuel : Nat} {lim : Depth} {ws : Words} {vs : List Value}

def whileOp (g p : Program) : Instruction :=
  .loop 0 0 (g ++ .br_if 1 :: (p ++ [.br 0])) [] []

theorem Fragment.restart (s : Fragment m im entry arity n body ps off ts p)
    (safe : ts.length ≤ s.floor) (result : s.out = ts)
    (children : Ready m im e pos s.need lim) (fit : Fits ws ps.length ts vs)
    (limit : lim.allows fuel)
    (ends : exec fuel m st (state ps ws vs) (p ++ [.br 0]) host ≠ .OutOfFuel) :
    ∃ us, Fits us ps.length ts vs ∧
      exec fuel m st (state ps ws vs) (p ++ [.br 0]) host = .Break 0 st (state ps us vs) ∧
      SegmentRun m im e pos entry arity ps.length n body s.last off s.need ws us lim := by
  rw [exec_append] at ends ⊢
  have ok : exec fuel m st (state ps ws vs) p host ≠ .OutOfFuel := by
    intro bad
    rw [bad] at ends
    exact ends rfl
  obtain ⟨us, ys, valid, holds, step, path⟩ := s.run children fit limit ok
  rw [result] at valid
  have eq := holds ts.length safe
  rw [fit.length, valid.length, Nat.sub_self, List.drop_zero, List.drop_zero] at eq
  subst ys
  refine ⟨us, valid, ?_, path⟩
  rw [step] at ends ⊢
  cases fuel with
  | zero =>
    change exec 0 m st (state ps us vs) [.br 0] host ≠ .OutOfFuel at ends
    exact False.elim (ends (by rw [exec, execOne.eq_def]))
  | succ f => simp only [exec, execOne.eq_def]

theorem Fragment.whileRun (a : Fragment m im entry arity n body ps off ts g)
    (b : Fragment m im entry arity n body ps (a.last+21) ts p)
    (guardSafe : ts.length ≤ a.floor) (safe : ts.length ≤ b.floor)
    (result : a.out = .i32 :: ts) (stable : b.out = ts)
    (room : ps.length+ts.length < n)
    (test : testOK (Copy.window arity body ps.length) a.last (ps.length+ts.length) (a.last+21) = true)
    (leave : jmpOK (Copy.window arity body ps.length) (a.last+16) (b.last+5) = true)
    (jump : jmpOK (Copy.window arity body ps.length) b.last off = true)
    (children : Ready m im e pos (a.need ++ b.need) lim) (fit : Fits ws ps.length ts vs)
    (limit : lim.allows fuel)
    (ends : execOne fuel m st (state ps ws vs) (whileOp g p) host ≠ .OutOfFuel) :
    ∃ us, Fits us ps.length ts vs ∧
      execOne fuel m st (state ps ws vs) (whileOp g p) host =
        .Break 0 st (state ps us vs) ∧
      SegmentRun m im e pos entry arity ps.length n body (b.last+5) off (a.need ++ b.need) ws us lim := by
  induction fuel generalizing ws with
  | zero => simp [execOne.eq_def] at ends
  | succ f ih =>
    have down := Depth.down limit (Nat.le_succ _)
    rw [whileOp, execOne_loop_succ] at ends ⊢
    have ok : exec f m st (state ps ws vs) (g ++ .br_if 1 :: (p ++ [.br 0])) host ≠ .OutOfFuel := by
      intro bad
      rw [bad] at ends
      exact ends rfl
    have left : Ready m im e pos a.need lim := fun j fn h => children j fn (List.mem_append_left _ h)
    obtain ⟨us, x, value, inputs, eq, path⟩ := a.conditionThen 1 _ guardSafe result left fit down ok
    have gate : Runs (Copy.window arity body ps.length) n a.last
        (if x = 0 then a.last+21 else a.last+16) us us := Runs.choose room value test
    rw [eq] at ends ⊢
    by_cases go : x = 0
    · rw [ite_eq_left go] at gate ends ⊢
      have right : Ready m im e pos b.need lim := fun j fn h => children j fn (List.mem_append_right _ h)
      have more : exec f m st (state ps us vs) (p ++ [.br 0]) host ≠ .OutOfFuel := by
        intro bad
        rw [bad] at ends
        exact ends rfl
      obtain ⟨ys, mid, step, move⟩ := b.restart safe stable right inputs down more
      rw [step] at ends ⊢
      have cont : execOne f m st (state ps ys vs) (whileOp g p) host ≠ .OutOfFuel := by
        simpa only [whileOp, state, List.drop_zero, List.take_zero, List.nil_append] using ends
      obtain ⟨zs, kept, final, rest⟩ := ih mid down cont
      refine ⟨zs, kept, ?_, ?_⟩
      · simpa only [whileOp, state, List.drop_zero, List.take_zero, List.nil_append] using final
      · intro X r s v w base bp low ptr balance start text ct bound reserve active
        obtain ⟨book, cover, backed⟩ := reserve
        refine (path ct bound ⟨book, fun j h => cover j (List.mem_append_left _ h), backed⟩ active).bind ?_
        intro _ _ atTest
        refine (atTest.chunk ct gate).bind ?_
        intro _ _ beginBody
        refine (move ct bound ⟨book, fun j h => cover j (List.mem_append_right _ h), backed⟩ beginBody).bind ?_
        intro _ _ done
        refine (done.chunk ct (Runs.skip jump)).bind ?_
        exact fun _ _ back => rest ct bound ⟨book, cover, backed⟩ back
    · rw [ite_eq_right go] at gate ⊢
      refine ⟨us, inputs, rfl, ?_⟩
      intro X r s v w base bp low ptr balance start text ct bound reserve active
      obtain ⟨book, cover, backed⟩ := reserve
      refine (path ct bound ⟨book, fun j h => cover j (List.mem_append_left _ h), backed⟩ active).bind ?_
      exact fun _ _ next => next.chunk ct (gate.join (Runs.skip leave))

def whileBlock (g p : Program) : Instruction := .block 0 0 [whileOp g p] [] []

def Fragment.whileLoop (a : Fragment m im entry arity n body ps off ts g)
    (b : Fragment m im entry arity n body ps (a.last+21) ts p) :
    Option (Fragment m im entry arity n body ps off ts [whileBlock g p]) :=
  let slot := ps.length+ts.length
  let text := Copy.window arity body ps.length
  if ok : ts.length ≤ a.floor ∧ ts.length ≤ b.floor ∧
      a.out = .i32 :: ts ∧ b.out = ts ∧ slot < n ∧ testOK text a.last slot (a.last+21) ∧
      jmpOK text (a.last+16) (b.last+5) ∧ jmpOK text b.last off then
    let uniform : Flat.Uniform [whileBlock g p] :=
      Flat.cons (Flat.block (Flat.cons (Flat.loop (Flat.append a.packed
        (Flat.cons (Flat.breakIf 1) (Flat.append b.packed
          (Flat.cons (Flat.br 0) Flat.empty))))) Flat.empty)) Flat.empty
    some ⟨b.last+5, ts, ts.length, a.need ++ b.need, uniform, by
      intro e pos lim children ws vs fit α fuel st host limit ends
      obtain ⟨left, right, out, stable, room, test, leave, jump⟩ := ok
      cases fuel with
      | zero => simp [exec, execOne.eq_def] at ends
      | succ f =>
        have done : execOne f m st (state ps ws vs) (whileOp g p) host ≠ .OutOfFuel := by
          intro bad
          rw [exec, whileBlock, execOne.eq_def] at ends
          simp only [exec, bad] at ends
          exact ends rfl
        obtain ⟨us, result, step, path⟩ :=
          a.whileRun b left right out stable room test leave jump children fit (Depth.down limit (Nat.le_succ _)) done
        refine ⟨us, vs, result, .refl, ?_, path⟩
        rw [exec, whileBlock, execOne.eq_def]
        simp only [exec, step]
        simp [state]⟩
  else none

structure WhileParts (loop : Program) where
  guardCode : Program
  update : Program
  eq : loop = guardCode ++ .br_if 1 :: (update ++ [.br 0])

def whileParts (loop : Program) : Option (WhileParts loop) := do
  let test : Instruction → Bool := fun op => match op with | .br_if .. => false | _ => true
  let guardCode := loop.takeWhile test
  match eq : loop.dropWhile test with
  | .br_if 1 :: rest =>
    match last : rest.reverse with
    | .br 0 :: rev =>
      let ending : rest = rev.reverse ++ [.br 0] := by simpa using congrArg List.reverse last
      return ⟨guardCode, rev.reverse, by
        rw [← ending, ← eq]
        exact List.takeWhile_append_dropWhile.symm⟩
    | _ => none
  | _ => none

#print axioms Fragment.whileRun
#print axioms Fragment.whileLoop
#print axioms whileParts

end LeanExe.X86.Native.Typed
