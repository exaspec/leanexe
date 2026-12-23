module

public import DirectX86.Shifts

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

open Slot Stays

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {src dst k steps next : Nat} {ws us vs : Words}

variable {base : Nat} {s : Stack} {target : Target} {m : Module} {d : Nat}
    {ls : List Target} {prog : Program} {out : Option Stack}

def carry (f : Frame) (target : Target) (tail : Stack) (ws : Words) :=
  moved ws (f.locals.length+target.height) (f.locals.length+tail.length) target.carried.length

theorem Seen.branch (h : Seen v (Native.branch v.frame base s target) a () b)
    (room : v.slots ≤ n) (label : v.labels.labels[target.label]? = some (some q)) :
    ∃ tail steps, s = target.carried ++ tail ∧ base ≤ tail.length ∧ target.height ≤ tail.length ∧
      Travel v.image n a.code.size q ws (carry v.frame target tail ws) (steps+1) := by
  unfold Native.branch at h
  obtain ⟨tail,_,pop,act⟩ := h.split (consume_t _ _ _) (by preserve)
  obtain ⟨eq,level,rfl⟩ := pop.consume
  split at act
  · rename_i order
    obtain ⟨_,_,moves,go⟩ := act.split (by preserve) (fun _ => jump_t _)
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at moves
    have same : ([:target.carried.length] : Std.Legacy.Range).size = target.carried.length := by
      simp [Std.Legacy.Range.size]
    rw [same] at moves
    change Seen v (consecutive
      (shift (v.frame.locals.length+target.height) (v.frame.locals.length+tail.length))
        0 target.carried.length) _ () _ at moves
    obtain ⟨steps,run⟩ := moves.shifts (ws := ws) (by omega) room
    exact ⟨tail,steps,eq,level,order,run.thenDo (go.jump label)⟩
  · have bad := act.run
    contradiction

theorem Pending.go (h : Pending v m d ls base s (.br i::prog) a out b)
    (room : v.slots ≤ n) (found : ls[i]? = some target)
    (label : v.labels.labels[target.label]? = some (some q)) :
    out = none ∧
    ∃ tail steps, s = target.carried ++ tail ∧ base ≤ tail.length ∧ target.height ≤ tail.length ∧
      Travel v.image n a.code.size q ws (carry v.frame target tail ws) (steps+1) := by
  obtain ⟨dst,hit,code,stop⟩ := h.br
  rw [found] at hit
  cases hit
  exact ⟨stop,code.branch room label⟩

#print axioms Seen.branch
#print axioms Pending.go

end LeanExe.X86.Native.Interval
