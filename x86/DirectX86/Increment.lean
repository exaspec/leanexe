module

public import DirectX86.Scratch

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Slot

def incrementOK (code : List Byte) :=
  Copy.argOK code 0 0 &&
  checkFill code 15 1 (.localWord 0) &&
  Global.getOK code 31 0 2 &&
  pairOK code 51 1 3 .add &&
  checkFill code 78 0 (.localWord 1)

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
    {st : Wasm.Store α} {v w : MachineView} {start size idx : Nat} {code : List Byte}
    {a b : IntRegs} {f : StackMap s size} {ws : Words} {old delta : UInt64}

theorem increment (call : Prepared m im idx X s [.i64 delta] st a v)
    (live : Live X f start code v ws b w) (head : st.globals.globals[0]? = some (.i64 old))
    (available : 0 < s.count) (room : 2 < size/8)
    (text : start + code.length ≤ s.code + im.code.size) (ok : incrementOK code = true) :
    Reaches X (fun c u => ∃ us, Scratch X start code f.bp (size/8) us 94 b w c u ∧
      us 0 = delta + old ∧ us 1 = delta + old) 13 b w := by
  simp only [incrementOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨arg, read⟩, get⟩, add⟩, tee⟩ := ok
  have zero : 0 < size/8 := by omega
  have one : 1 < size/8 := by omega
  obtain ⟨argCell, _⟩ := call.placed.argumentCell (x := delta) call rfl available text live.wrote live.atPC
  refine (Copy.takeArg (by decide : 0 < 1) zero argCell live.atPC live.sourceReg arg).bind ?_
  intro c u copied
  refine (fillDF (arg := .localWord 0) copied.1 zero one read).bind ?_
  intro d z filled
  have init := Scratch.thenDo copied filled
  have path := Scratch.localWrites live init
  have ptr := call.placed.table ((init.2.1 _ (by decide) (by decide)).trans live.instanceReg)
    call.data path
  obtain ⟨bank, _⟩ := call.placed.tableCell call.data head text path init.1
  refine (Global.getWord init.1 ptr bank (by decide : 0 < 1) room get).bind ?_
  intro e p loaded
  refine (pairDF loaded.1 (i := 1) room add).bind ?_
  intro g q sum
  refine (fillDF (arg := .localWord 1) sum.1 one zero tee).mono ?_
  intro k r done
  exact ⟨_, Scratch.thenDo (Scratch.thenDo (Scratch.thenDo init loaded) sum) done, rfl, rfl⟩

#print axioms increment

end LeanExe.X86.Execution
