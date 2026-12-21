module

public import DirectX86.StringIteration

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {s : WpEnv} {x : InstrState} {r : Regs} {i : Nat} {q : U64}
variable {fromPtr : Option U64} {vals ws : Words}

open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V : MachineView}
variable {len : Nat}

theorem withRf_ordinary {config : UserConfig} (o : Ordinary config r) (b : Bool) :
    Ordinary config (withRf r b) := ⟨{o.user with},o.system,o.hidden⟩

theorem Result.ordinary {config : UserConfig} {u : Regs}
    (h : Result X base code fromPtr q count vals V r len () u x) (o : Ordinary config r) :
    Ordinary config u := by
  rcases h.2 with ⟨rfl,_⟩|⟨_,_,_,_,b,_,rfl⟩
  · exact advance_ordinary (o.fetched _)
  · exact withRf_ordinary (advance_ordinary o) b

theorem iterate_start
    (maps : Mapped s X V) (area : Area X base code fromPtr q count vals ws V)
    (start : s.env.start = r) (o : Ordinary s.config r)
    (regs : Registers r fromPtr q count vals)
    (resume : CanRestart s X base code fromPtr q count vals V r)
    (pos : 0 < count) (rs : s.Restarts ⟨r,V.mem,false⟩) (fuel : Nat) :
    s.Runs ((ins fromPtr).iterate fuel) (following r len) ⟨r,V.mem,false⟩
      (Result X base code fromPtr q count vals V r len) := by
  have empty : Copy.placed ws vals 0 = ws := by funext i; simp [Copy.placed]
  have wrote : Wrote X base code fromPtr q count vals V 0 V.mem := ⟨V,rfl,.refl,ws,empty.symm ▸ area⟩
  have args : Registers (following r len) fromPtr q count vals := {regs with}
  have h := iterate (len := len) maps start o regs resume pos (x := ⟨r,V.mem,false⟩)
    regs.same.symm wrote rs fuel
  rwa [args.same] at h

theorem execute
    (maps : Mapped s X V) (area : Area X base code fromPtr q count vals ws V)
    (start : s.env.start = r) (o : Ordinary s.config r)
    (regs : Registers r fromPtr q count vals)
    (resume : CanRestart s X base code fromPtr q count vals V r)
    (pos : 0 < count) (rs : s.Restarts ⟨r,V.mem,false⟩) :
    s.Runs (ins fromPtr).run (following r len) ⟨r,V.mem,false⟩
      (Result X base code fromPtr q count vals V r len) := by
  rw [StringInstr.run,repeated,ite_eq_right (by decide),StringInstr.repeated]
  refine .bind (.done rfl (.bind (.done (remaining (r := following r len) regs.cx) ?_)))
  refine .when (fun _ => ?_) fun no => False.elim (by simp [Nat.ne_of_gt pos] at no)
  refine .bind (.lift ⟨trivial,fun b _ => .bind (.done rfl ?_)⟩)
  refine .bind (upto_after fun d _ => .bind ((iterate_start maps area start o regs resume pos rs d).mono ?_))
  rintro _ u y h
  refine .bind (.done rfl ?_)
  rw [noStep (h.ordinary o)]
  exact h

#print axioms execute

end LeanExe.X86.Memory.String
