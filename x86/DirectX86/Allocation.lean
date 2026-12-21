module

public import DirectX86.DataTransfer
public import DirectX86.Travel

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

structure Allocation {α : Type} (m : Wasm.Module) (im : Native.Image) (X : Setting)
    (s : Site) (h : Host α) (x : Machine) (size debit stop : Nat) where
  layout : StackMap s size
  caller : Words
  target : (caller 2).toBitVec = s.returnTo
  rsp : (x.a.gpr.get .rsp).toNat + 8 = s.stackTop
  placed : Placed s m im
  policy : Budget.restartSafe X.config
  cpu : X.config.Supports processorFeatures
  stable : h.stable X
  clean : ∀ r ∈ s.regions m im, PrivateDisjoint h r
  lower : 21 ≤ stop
  upper : stop ≤ im.code.size
  enough : debit ≤ s.budget.toNat
  space : debit ≤ s.stackBytes
  proof : ∃ fn extra guard reserve, FrameContract fn extra size debit guard reserve
    (chunk im (stop-21) 21)

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

def Allocation.balance (_ : Allocation m im X s h x size debit stop) :=
  s.budget - Bits.ofNat 64 debit

structure Backing (F : Allocation m im X s h x size debit stop) (v : MachineView) : Prop where
  apart : v.kernel.space.Apart
  code : Installed X v s im
  caller : Kept m X s h x.v v
  stack : ∀ i, s.stackLow + 8*(i+1) ≤ s.stackTop → ∃ u, word X v (s.stackLow + 8*i) u
  vector : ∀ i, i < s.count → ∃ u, word X v (s.vector.toNat + 8*i) u
  saves : ∀ i, i < 3 → word X v (F.layout.sp.toNat + 8*i) (saved x.a F.caller i).toBitVec

structure Resident (F : Allocation m im X s h x size debit stop) (st : Wasm.Store α)
    (ws : Words) (y : Machine) : Prop where
  backing : Backing F y.v
  data : Data m X s.instancePtr st y.v F.balance
  world : h.world st.host y.v
  admits : h.admits st.host
  cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) ws y.v
  rsp : y.a.gpr.get .rsp = F.layout.bp
  instanceReg : y.a.gpr.get .r12 = s.instancePtr.base
  vectorReg : y.a.gpr.get .r13 = s.vector
  retained : Retains x.a y.a
  df : y.a.flags.df = false
  fp : y.f.standard

def InFrame (F : Allocation m im X s h x size debit stop) (st : Wasm.Store α)
    (ws : Words) (p : Nat) (y : Machine) : Prop :=
  Resident F st ws y ∧ y.a.rip = pc s.code p

theorem Allocation.available (F : Allocation m im X s h x size debit stop) :
    F.balance.toNat + debit = s.budget.toNat := by
  have := F.enough
  have : debit < 2^64 := Nat.lt_of_le_of_lt this s.budget.isLt
  change BitVec.toNat (s.budget - Bits.ofNat 64 debit) + _ = _
  rw [BitVec.toNat_sub_of_le]
  · change s.budget.toNat - debit % 2^64 + debit = _
    omega
  · exact Nat.le_trans (Nat.mod_le _ _) F.enough

theorem Allocation.room (F : Allocation m im X s h x size debit stop) :
    s.stackLow + 8 ≤ F.layout.bp.toNat := by
  obtain ⟨_,_,_,_,frame⟩ := F.proof
  have := frame.accounts
  have space := F.space
  unfold Site.stackBytes at space
  have := F.placed.room
  have := F.layout.base
  have := F.layout.top
  omega

theorem Allocation.aligned (F : Allocation m im X s h x size debit stop) :
    F.layout.bp.toNat % 16 = 0 := by
  obtain ⟨_,_,_,_,frame⟩ := F.proof
  have := frame.alignment
  have := F.placed.call
  have := F.layout.base
  have := F.layout.top
  omega

theorem InFrame.slots (r : InFrame F st ws p y) :
    At X s.code (Interval.text im) F.layout.bp (size/8) ws p y.a y.v :=
  ⟨r.2, r.1.rsp, r.1.cells⟩

theorem Backing.change (r : Backing F v) (step : Writes X P v w)
    (inside : ∀ i, P i → s.owned m i) (clean : clear P F.layout.saves) :
    Backing F w := by
  have writes := step.weaken inside
  refine ⟨by rw [step.kernel]; exact r.apart, writes.installed F.placed r.code,
    Kept.trans r.caller writes.kept, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨_,u⟩ := r.stack i hi
    exact u.refresh step.kernel
  · intro i hi
    obtain ⟨_,u⟩ := r.vector i hi
    exact u.refresh step.kernel
  · intro i hi
    apply step.word (r.saves i hi)
    intro j hit
    apply clean
    simp only [Region.contains, StackMap.saves] at *
    omega

#print axioms Allocation.room
#print axioms Backing.change

end LeanExe.X86.Execution
