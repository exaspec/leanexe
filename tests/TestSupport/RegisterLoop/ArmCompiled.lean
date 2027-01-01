module

public import TestSupport.RegisterLoop.Compiled
public import LeanExe.A64.Proof.Shift
public import LeanExe.A64.Image

@[expose] public section

/-! The ordinary AArch64 generator on the same four-argument function. -/

namespace RegisterLoop.ArmCompiled

open LeanExe.A64 Wasm

set_option maxRecDepth 5000

def fn : Wasm.Function := compiled.module.funcs[2]'(by decide +kernel)
def targets : Table := fun _ => none
def shared : Shared := ⟨260, 260, 260, 260, 1, [], false⟩
def code : List Instr := (genFunction targets shared 0 fn).toOption.getD []
def bytes : ByteArray := ⟨(imageBytes code).toArray⟩

theorem gen : genFunction targets shared 0 fn = .ok code := by rfl
theorem count : code.length = 65 := by decide +kernel
theorem entry : compiled.module.funcs[2]? = some fn := by rfl
theorem args : fn.params = [.i64, .i64, .i64, .i64] := by rfl
theorem returns : fn.results = [.i64] := by rfl

theorem need : NeedOk (fun _ => 0) (frameSize (fn.params.length + fn.locals.length)) fn.body 384 := by
  right
  decide +kernel

theorem placed {pc : UInt64} (room : pc.toNat + 260 < 2 ^ 64) :
    genFunction targets (shared.shift pc) pc fn = .ok code := by
  have shifts : Moves pc (pc.toNat : Int) 260 := by
    simp only [Moves, UInt64.toNat_add, UInt64.reduceToNat]
    omega
  have tab : SharedMoves pc (pc.toNat : Int) shared targets :=
    ⟨shifts, shifts, shifts, shifts, fun _ _ h => nomatch h⟩
  have all : MovesFrom pc (pc.toNat : Int) 0 code.length := by
    rw [count]
    intro j hj
    simp only [Moves, after, UInt64.zero_add, UInt64.toNat_add, UInt64.toNat_mul,
      UInt64.reduceToNat, UInt64.toNat_ofNat']
    omega
  have result := genFunction_shift tab gen all
  rw [UInt64.zero_add] at result
  exact result

def vals (s : State) : List Value :=
  [.i64 (s.regs 3), .i64 (s.regs 2), .i64 (s.regs 1), .i64 (s.regs 0)]

def expected (s : State) := repeatAffine (s.regs 0) (s.regs 1) (s.regs 2) (s.regs 3)

theorem wasm (s : State) (st : Store Unit) :
    ∃ fuel, Wasm.run fuel compiled.module 2 st (vals s) = .Success [.i64 (expected s)] st := by
  have runs := call {} st (s.regs 0) (s.regs 1) (s.regs 2) (s.regs 3)
  obtain ⟨n, ok⟩ := runs.terminatesWith
  obtain ⟨_, _, eq, rfl, rfl⟩ := ok n le_rfl
  exact ⟨n, eq⟩

theorem argsIn (s : State) : StackRel s (vals s) := by
  refine ⟨show 4 ≤ 26 by decide, ?_⟩
  intro k hk
  change k < 4 at hk
  interval_cases k <;> rfl

theorem baseline (P : Platform) (read : UInt64 → Option UInt32) (s : State) (st : Store Unit)
    (room : s.pc.toNat + 260 < 2 ^ 64) (installed : CodeAt read s.pc code)
    (stack : StackOk P s) (enough : 384 ≤ (s.sp - s.x 18).toNat) (store : StoreRel P 1 [] st s) :
    ∃ t, Reach P read s t ∧ t.pc = s.x 30 ∧ t.sp = s.sp ∧ t.x 18 = s.x 18 ∧ t.io = s.io ∧
      MemFrame s.sp 0 s t ∧ t.regs 0 = expected s ∧ StoreRel P 1 [] st t := by
  obtain ⟨fuel, ran⟩ := wasm s st
  have calls : CallsOk P read fuel compiled.module targets (shared.shift s.pc) (fun _ => 0) :=
    ⟨(fun h => nomatch h), fun _ _ h => nomatch h⟩
  have tys : LeanExe.ProofKit.Typed fn.params.reverse ((vals s).take fn.params.length) := by
    rw [args]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  have registers : StackRel s ((vals s).take fn.params.length) := by rw [args]; exact argsIn s
  have sim := run_outcome P read (by rfl) (by rfl) entry (placed room) installed calls need
    st (vals s) s (by rw [args]; exact le_rfl) tys rfl stack store registers
  rw [ran] at sim
  have success := sim.resolve_left (fun overflow => (Nat.not_lt.mpr enough) overflow.1)
  rw [CallResult, returns] at success
  obtain ⟨t, path, pc, sp, limit, io, frame, _, _, ret, _, after⟩ := success
  exact ⟨t, path, pc, sp, limit, io, frame, ret.2 0 (show 0 < 1 by decide), after⟩

def Executes (file : ByteArray) : Prop :=
  file.size = 260 ∧ ∀ (P : Platform) (s : State) (st : Store Unit),
    s.pc.toNat + 260 < 2 ^ 64 →
    (∀ j (hj : j < file.size), s.mem (s.pc + UInt64.ofNat j) = file[j]) →
    StackOk P s → 384 ≤ (s.sp - s.x 18).toNat → StoreRel P 1 [] st s →
    ∃ t, Reach P (fetchFrom s.mem s.pc 65) s t ∧ t.pc = s.x 30 ∧ t.sp = s.sp ∧
      t.x 18 = s.x 18 ∧ t.io = s.io ∧ MemFrame s.sp 0 s t ∧ t.regs 0 = expected s ∧
      StoreRel P 1 [] st t

theorem verify {file : ByteArray} (eq : file = bytes) : Executes file := by
  subst file
  refine ⟨by decide +kernel, fun P s st room installed => baseline P _ s st room ?_⟩
  rw [← count]
  apply codeAt_fetchFrom (is := code) (by rw [count]; decide)
  intro j hj
  have sz : j < bytes.size := by simpa [bytes, ByteArray.size] using hj
  simpa [bytes, ByteArray.getElem_eq_getElem_data] using installed j sz

#print axioms verify

end RegisterLoop.ArmCompiled
