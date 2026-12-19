module

public import DirectX86.NestedMemory
public import DirectX86.DetPlus

/-! The value in slot four is live across the call using slots five
through eight. Follow the call with the actual stack addition. -/

@[expose] public section

open X86 X86.Demo X86.User
namespace LeanExe.X86.DetPlus
open LeanExe.X86.Link LeanExe.X86.Dispatch LeanExe.X86.Slot

def setupBytes : List Byte :=
  [0x4c,0x89,0xe7,0x48,0x8d,0xb4,0x24,40,0,0,0,0xe8,0x0b,0xfe,0xff,0xff,
   0x85,0xc0,0x0f,0x85,66,0,0,0]

def code : List Byte := setupBytes ++ (block .add 4).map UInt8.toBitVec

def value (ws : Words) : UInt64 := ws 5 * ws 8 - ws 6 * ws 7

def after (ws : Words) : Words := put (put ws 5 (value ws)) 4 (ws 4 + value ws)

theorem result_eq {ws : Words} {y : UInt64}
    (rest : Continues source 0 4 (fromSlot ws 5) y) : y = value ws := by
  obtain ⟨extra, more⟩ := rest
  let st : Wasm.Store Unit := source.initialStore
  let host := Wasm.HostEnv.empty (α := Unit)
  have same := more 0 st host [] [] [.i64 (ws 4)] []
  have run := Wasm.run_append_of_success (m := source) (id := 0) (f := Det.fn)
    rfl rfl rfl (inner (ws 5) (ws 6) (ws 7) (ws 8) (0+extra) st host) [.i64 (ws 4)]
  change Wasm.run (0+extra+1) source 0 st
    ((arguments 4 (fromSlot ws 5)).reverse ++ [.i64 (ws 4)]) host =
    .Success [.i64 (value ws), .i64 (ws 4)] st at run
  simp only [Wasm.exec, Wasm.execOne.eq_def, run] at same
  exact (Wasm.Value.i64.inj (List.cons.inj (congrArg Wasm.Locals.values
    (Wasm.Continuation.Fallthrough.inj same).2)).1).symm

theorem add (ws : Words) :
    Interval 9 (put ws 5 (value ws)) (after ws) (block .add 4) 4 := by
  exact Interval.binary (op := .add) (i := 4) (implements (by decide +kernel)) (by decide)

#print axioms result_eq
#print axioms add

theorem checked :
    checkSite (setupBytes.take 16) 485 0 5 = true ∧ statusOK (setupBytes.drop 16) 66 = true := by
  decide +kernel

def Done (X : Setting) (a : IntRegs) (v : MachineView) (base : Nat)
    (ws : Words) (p balance frame : U64) (b : IntRegs) (w : MachineView) : Prop :=
  At X (base+485) code (a.gpr.get .rsp) 9 (after ws) 51 b w ∧
    b.gpr.get .r12 = a.gpr.get .r12 ∧ b.gpr.get .r13 = a.gpr.get .r13 ∧
    Retains a b ∧ NestedMemory X frame ((a.gpr.get .rsp).toNat + 8*9) p v w ∧
    Budget.Field X w p balance

theorem execute {exe : Disk} {pos : Nat} (callee : RunsLinked exe pos 305 56 80 4 7 46 source 0)
    {X : Setting} {a : IntRegs} {v : MachineView} {base : Nat}
    {sp frame p balance : U64} {saves ws scratch : Words}
    (start : a.rip = pc (base+485) 0) (fits : base+596 < 2^47)
    (context : CallerFrame X a v (base+485) 9 5 4 code ws p frame)
    (ready : PreparedCall exe pos 305 56 7 X (prepare a 5) v base 4 sp frame p
      (addr (a.gpr.get .rsp) 5) balance saves (fromSlot ws 5) scratch)
    (policy : Budget.restartSafe X.config) (funds : 80 ≤ balance.toNat) :
    Reaches X (Done X a v base ws p balance frame) 55 a v := by
  have h : Window X a v setupBytes base 485 0 5 66 := by
    refine ⟨checked.1, checked.2, rfl, start, by omega, ?_, context.old.text.take 24⟩
    rw [show pc (base+485+16) 8 + 66 = pc base 575 from (BitVec.ofNat_add ..).symm]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have covers : base+485+24 ≤ base+485+code.length := by
    change base+485+24 ≤ base+485+51
    omega
  refine (callee.caller h ready covers policy funds (by decide) rfl
    (fn := Det.fn) rfl rfl context).bind (k := 4) ?_
  rintro b w ⟨y, ret, cells, sourceRun⟩
  obtain rfl := result_eq sourceRun
  have mem := ret.nested context.old (by decide) ready.below
  obtain ⟨ip, rsp, r12, r13, saved, _, _, _, field, _, _⟩ := ret
  rw [rsp] at cells
  refine (add ws X (base+485) (a.gpr.get .rsp) b w setupBytes [] ⟨ip, rsp, cells⟩).mono ?_
  rintro c u ⟨next, keep, outside⟩
  refine ⟨next, ?_, ?_, saved.trans keep.retains, mem.post outside ready.below (by omega),
    outside.field field context.disjoint⟩
  · exact (keep _ (by decide) (by decide)).trans r12
  · exact (keep _ (by decide) (by decide)).trans r13

#print axioms checked
#print axioms execute

end LeanExe.X86.DetPlus
