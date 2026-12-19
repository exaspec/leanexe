module

public import DirectX86.DetPlusBody
public import DirectX86.CallerInput

/-! The whole wrapper body, starting with the four incoming locals and
arbitrary contents of the five expression slots. -/

@[expose] public section

open X86 X86.Demo X86.User
namespace LeanExe.X86.DetPlus
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot

def inputs : List UInt8 :=
  pushLiteral 1 4 ++ pushLocal 0 5 ++ pushLocal 1 6 ++ pushLocal 2 7 ++ pushLocal 3 8

def body : List Byte := inputs.map UInt8.toBitVec ++ code

def loaded (ws : Words) : Words :=
  put (put (put (put (put ws 4 1) 5 (ws 0)) 6 (ws 1)) 7 (ws 2)) 8 (ws 3)

private theorem localWord (ws : Words) {i dst : Nat} (src : i < 9) (out : dst < 9)
    (ok : checkFill ((pushLocal i dst).map UInt8.toBitVec) 0 dst (.localWord i) = true) :
    Interval 9 ws (put ws dst (ws i)) (pushLocal i dst) 2 :=
  Interval.fill (arg := .localWord i) src out ok (by simp [pushLocal, Native.word, Native.le, Input.width])

theorem prepareInputs (ws : Words) : Interval 9 ws (loaded ws) inputs 10 := by
  have a : Interval 9 ws (put ws 4 1) (pushLiteral 1 4) 2 :=
    Interval.fill (arg := .literal 1) trivial (by decide) (by decide +kernel) rfl
  have b := a.append (localWord _ (i := 0) (dst := 5) (by decide) (by decide) (by decide +kernel))
  have c := b.append (localWord _ (i := 1) (dst := 6) (by decide) (by decide) (by decide +kernel))
  have d := c.append (localWord _ (i := 2) (dst := 7) (by decide) (by decide) (by decide +kernel))
  exact d.append (localWord _ (i := 3) (dst := 8) (by decide) (by decide) (by decide +kernel))

theorem body_run {exe : Disk} {pos : Nat} (callee : RunsLinked exe pos 305 56 80 4 7 46 source 0)
    {X : Setting} {a : IntRegs} {v : MachineView} {base : Nat}
    {sp frame p balance : U64} {saves ws scratch : Words}
    (start : a.rip = pc (base+403) 0) (fits : base+596 < 2^47)
    (context : CallerFrame X a v (base+403) 9 5 4 body ws p frame)
    (ready : PreparedCall exe pos 305 56 7 X (prepare a 5) v base 4 sp frame p
      (addr (a.gpr.get .rsp) 5) balance saves (fromSlot ws 5) scratch)
    (policy : Budget.restartSafe X.config) (funds : 80 ≤ balance.toNat) :
    Reaches X (Done X a v base (loaded ws) p balance frame) 65 a v := by
  refine (prepareInputs ws X (base+403) (a.gpr.get .rsp) a v [] code
    ⟨start, rfl, context.old⟩).bind (k := 55) ?_
  rintro b w ⟨⟨rip, rsp, cells⟩, keep, out⟩
  have prepared := ready.arguments context keep out cells
  change Cells X (base+403) (inputs.map UInt8.toBitVec ++ code) _ _ _ _ at cells
  have next : CallerFrame X b w (base+485) 9 5 4 code (loaded ws) p frame := by
    refine ⟨?_, context.fits, context.space, context.text, context.field, ?_⟩
    · rw [rsp]
      exact cells.dropCode
    · rw [rsp]
      exact context.disjoint
  refine (execute callee rip fits next prepared policy funds).mono ?_
  rintro c u ⟨loc, r12, r13, saved, mem, field⟩
  rw [rsp] at loc mem
  exact ⟨loc, r12.trans (keep _ (by decide) (by decide)),
    r13.trans (keep _ (by decide) (by decide)), keep.retains.trans saved,
    mem.pre out ready.below (by omega), field⟩

#print axioms prepareInputs
#print axioms body_run

end LeanExe.X86.DetPlus
