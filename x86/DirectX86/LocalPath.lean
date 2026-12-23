module

public import DirectX86.LoopPath
public import DirectX86.GeneralOps
public import DirectX86.DataOps

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.User.Linux X86.Demo
namespace LeanExe.X86.Loop
open Dispatch Slot

structure CodeAt (X : Setting) (v : MachineView) (base : Nat) (text : List Byte) : Prop where
  held : PointsTo v.kernel.space X.footprint v.mem .execute base text
  low : base + text.length < 2^47

variable {X : Setting} {v : MachineView} {a : IntRegs} {base off n dst : Nat}
  {text : List Byte} {op : Instr} {P : IntRegs → MachineView → Prop}

theorem CodeAt.fetch (code : CodeAt X v base text) (rip : a.rip = pc base off)
    (enc : matchesOp text off n op = true) :
    Fetches (fun _ _ _ => true) X.config X.footprint a v ((text.drop off).take n) op
      (pc base (off+n)) := by
  simp only [matchesOp, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at enc
  have decodes cpu : Decodes cpu ((text.drop off).take n) op :=
    fun _ => portableEncodingsDecode _ _ _ _ (Encode.extends_baseline rfl) enc.2
  rw [pc, ← Nat.add_assoc]
  exact .inCode code.held off n rip enc.1 code.low decodes (fun _ _ _ => rfl)

theorem CodeAt.step (code : CodeAt X v base text) (rip : a.rip = pc base off)
    (act : ∀ o env saved,
      let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, o, env⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes op {a with rip := pc base (off+n)} ⟨saved, v.mem, false⟩
        (fun b m => Path X P b {v with mem := m}))
    (enc : matchesOp text off n op = true) : Path X P a v :=
  .more (n := 0) (Q := Path X P) (Slot.step code.held code.low enc rip act) fun _ _ next => next

theorem CodeAt.set (code : CodeAt X v base text) (rip : a.rip = pc base off)
    {g value} (sets : Native.SetsKeepingDF op g value)
    (enc : matchesOp text off n op = true)
    (k : ∀ f : Flags, f.df = a.flags.df →
      Path X P {a.set g (value a.gpr) with flags := f, rip := pc base (off+n)} v) :
    Path X P a v :=
  code.step rip (fun _ _ _ _ _ => sets _ _ _ _ k) enc

theorem CodeAt.branch (code : CodeAt X v base text) (rip : a.rip = pc base off)
    (cond : Cond) (dest : Nat)
    (enc : matchesOp text off n (.branch (.jcc cond .b64
      (pc base dest - pc base (off+n)))) = true)
    (low : (pc base dest).toNat < 2^47)
    (yes : cond.holds a.flags = true → Path X P {a with rip := pc base dest} v)
    (no : cond.holds a.flags = false → Path X P {a with rip := pc base (off+n)} v) :
    Path X P a v := by
  refine code.step rip ?_ enc
  intro _ _ _ _ _ _
  apply Computes.jcc
  · dsimp only
    rwa [BitVec.add_comm, BitVec.sub_add_cancel]
  · dsimp only
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
    exact yes
  · exact no

theorem CodeAt.jump (code : CodeAt X v base text) (rip : a.rip = pc base off)
    (dest : Nat)
    (enc : matchesOp text off n (goto (pc base dest - pc base (off+n))) = true)
    (low : (pc base dest).toNat < 2^47) (k : Path X P {a with rip := pc base dest} v) :
    Path X P a v := by
  refine code.step rip ?_ enc
  intro _ _ _ _ _ _
  apply Slot.jumpTo <;> dsimp only <;> rwa [BitVec.add_comm, BitVec.sub_add_cancel]

#print axioms CodeAt.step
#print axioms CodeAt.branch

end LeanExe.X86.Loop
