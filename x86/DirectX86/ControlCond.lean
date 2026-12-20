module

public import DirectX86.ControlMotion
public import DirectX86.ControlSafe

/-! If/else with two independently checked paths. The taken path skips
the alternate using the installed displacement. Both paths rejoin with
the stack balanced and with the result words and parameters of the selected arm. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Link LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

theorem Motion.choose {rs : List ValueType} {pred : Condition} {lim : Depth} {m : Module} {im : Native.Image} {e : Disk}
    {pos entry arity k n off check mid : Nat} {body : List UInt8}
    {g yes no x : Program}
    (guardRun : Motion m im e pos entry arity k n body off check pred.height g x lim)
    (room : k+pred.lastSlot < n)
    (cmp : pred.check (Copy.window arity body k) check k = true)
    (test : testOK (Copy.window arity body k) (check+pred.size) k (mid+5) = true)
    {α : Type} {host : HostEnv α} {st : Store α} {fuel : Nat} {L : Placement}
    {a : IntRegs} {v : MachineView} {ws : Words} {Q : Post α}
    (limit : lim.allows fuel) (ct : L.valid entry arity k n body)
    (args : L.reserved m im e pos x lim) (start : L.atPC entry arity k n body ws off a v)
    (left : ∀ {f b w vs}, lim.allows f →
      L.atPC entry arity k n body vs (check+pred.size+16) b w →
      Follows L.X (exec f m st (frame k 0 vs) yes host) (Q ∘ leave rs.length []) b w)
    (right : ∀ {f b w vs}, lim.allows f → L.atPC entry arity k n body vs (mid+5) b w →
      Follows L.X (exec f m st (frame k 0 vs) no host) (Q ∘ leave rs.length []) b w) :
    Follows L.X (exec fuel m st (frame k 0 ws) (choice g yes no pred rs) host) Q a v := by
  cases fuel with
  | zero =>
    unfold choice
    cases g <;> simp only [List.nil_append, List.cons_append] <;> simp only [exec, execOne.eq_def] <;>
      exact fun h => False.elim (h rfl)
  | succ fuel =>
    refine guardRun.then_run limit ct args start ?_
    intro gs c z atC
    refine compare cmp room atC.here ?_
    intro e y atE
    let js := pred.changed gs k
    let flag := pred.test (gs k) (gs (k+1))
    have flagEq : js k = flag.toUInt64 := by simp [js, flag, Condition.changed, put]
    have restored : arguments k js = arguments k gs := Linear.arguments_keep (Nat.le_refl _)
    apply Follows.single
    refine conditional (x := flag) (vs := []) rfl ?_
    refine .more (LeanExe.X86.Native.Control.branch atE.1 (by omega : k < n) flagEq test) ?_
    rintro r j ⟨atR, keeps, rfl⟩
    have old := move ct atC atE
    apply Path.done
    apply block
    change Follows L.X (exec fuel m st (frame k 0 gs) (if flag ≠ 0 then yes else no) host)
      (Q ∘ leave rs.length []) r j
    have restore : frame k 0 gs = frame k 0 js := by simp [frame, Linear.values, restored]
    rw [restore]
    by_cases zero : flag = 0
    · rw [ite_eq_left zero] at atR
      rw [ite_eq_right (not_not.mpr zero)]
      exact right (Depth.down limit (Nat.le_succ _)) (move ct old ⟨atR, keeps, .refl⟩)
    · rw [ite_eq_right zero] at atR
      rw [ite_eq_left zero]
      exact left (Depth.down limit (Nat.le_succ _)) (move ct old ⟨atR, keeps, .refl⟩)

theorem Motion.branch {rs : List ValueType} {pred : Condition} {lim : Depth} {m : Module} {im : Native.Image} {e : Disk}
    {pos entry arity k n off check mid stop : Nat} {body : List UInt8}
    {g yes no x lhs rhs : Program}
    (guardRun : Motion m im e pos entry arity k n body off check pred.height g x lim)
    (room : k+pred.lastSlot < n)
    (cmp : pred.check (Copy.window arity body k) check k = true)
    (test : testOK (Copy.window arity body k) (check+pred.size) k (mid+5) = true)
    (left : Motion m im e pos entry arity k n body (check+pred.size+16) mid rs.length yes lhs lim)
    (skip : jmpOK (Copy.window arity body k) mid stop = true)
    (right : Motion m im e pos entry arity k n body (mid+5) stop rs.length no rhs lim) :
    Motion m im e pos entry arity k n body off stop rs.length (choice g yes no pred rs) (x ++ (lhs ++ rhs)) lim := by
  intro α host st fuel L a v ws limit ct av start
  obtain ⟨args, arms⟩ := Available.split av
  obtain ⟨yesSpace, noSpace⟩ := Available.split arms
  refine guardRun.choose room cmp test limit ct args start ?_ ?_
  · intro f b w vs bound here
    refine (left bound ct yesSpace here).bind ?_
    intro out b w post
    cases out with
    | Fallthrough =>
      obtain ⟨rfl, us, rfl, atB⟩ := post
      refine .more (jump atB.here skip) ?_
      rintro l q ⟨land, regs, rfl⟩
      exact .done ⟨rfl, us, by simp [carry, frame, values_take], move ct atB ⟨land, fun _ _ _ => by rw [regs], .refl⟩⟩
    | _ => exact False.elim post
  · intro f b w vs bound here
    refine (right bound ct noSpace here).bind ?_
    intro out b w post
    cases out with
    | Fallthrough =>
      obtain ⟨rfl, us, rfl, atB⟩ := post
      exact .done ⟨rfl, us, by simp [carry, frame, values_take], atB⟩
    | _ => exact False.elim post

#print axioms Motion.choose
#print axioms Motion.branch

end LeanExe.X86.Native.Control
