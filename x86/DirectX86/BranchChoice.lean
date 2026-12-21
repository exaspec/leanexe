module

public import DirectX86.TestRun
public import DirectX86.IfRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {src dst k steps next : Nat} {ws us vs : Words}
variable {base : Nat} {s : Stack} {target : Target} {m : Wasm.Module} {d : Nat}
    {ls : List Target} {prog : Wasm.Program} {out : Option Stack} {x : UInt32}

theorem Pending.conditional (h : Pending v m d ls base (.i32 :: s) (.br_if i::prog) a out b)
    (room : v.slots ≤ n) (found : ls[i]? = some target)
    (label : v.labels.labels[target.label]? = some (some q))
    (value : Represents (ws (v.frame.locals.length+s.length)).toBitVec (.i32 x)) :
    ∃ tail next, s = target.carried ++ tail ∧
      base ≤ tail.length ∧ target.height ≤ tail.length ∧
      Pending v m d ls base s prog next out b ∧
      (x = 0 → Travel v.image n a.code.size next.code.size ws ws 3) ∧
      (x ≠ 0 → ∃ k, Travel v.image n a.code.size q ws (carry v.frame target tail ws) (k+1)) := by
  obtain ⟨_,t,_,_,_,_,next,hit,fresh,test,jump,mark,rest⟩ := h.br_if
  rw [found] at hit
  cases hit
  have eq := test.exitIfZero.1
  have := (List.cons.inj eq).2
  subst t
  obtain ⟨tail,k,stack,level,deep,taken⟩ := jump.branch (ws := ws) room label
  obtain ⟨atMark,nextPos⟩ := mark.mark
  obtain ⟨_,_,check⟩ := test.test room atMark value
  rw [fresh.fresh.2] at check
  refine ⟨tail,next,stack,level,deep,rest,?_,?_⟩
  · intro zero
    rw [ite_eq_left zero] at check
    rw [nextPos]
    exact check
  · intro nz
    rw [ite_eq_right nz] at check
    exact ⟨3+k,check.thenDo taken⟩

#print axioms Pending.conditional

end LeanExe.X86.Native.Interval
