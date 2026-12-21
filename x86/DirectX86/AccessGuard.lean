module

public import DirectX86.CompareEnd
public import DirectX86.PageRule

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native Native.Interval

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}
  {z : Machine} {value : UInt64} {view : View} {first last : Builder}

variable {addr d : UInt32} {width : UInt8}

open _root_.X86.Insn

open Sim

theorem Placed.heapRange (placed : Placed s m im) :
    s.instancePtr.heap.toNat + 65536 * capacity m < 2^47 :=
  placed.low ⟨_,_⟩ (by simp [Site.regions,Instance.regions])

theorem effective {pages : Nat} (limit : pages ≤ capacity m)
    (good : addr.toNat + d.toNat + width.toNat ≤ pages*65536)
    (ok : ScalarWidth width) (placed : Placed s m im) :
    (addr+d).toNat = addr.toNat+d.toNat ∧
    (Bounds.sum addr d + s.instancePtr.heap).toNat = s.instancePtr.heap.toNat + (addr+d).toNat := by
  have := capacity_le m
  have low := placed.heapRange
  have := ok.pos
  have hd := d.toNat_lt
  have ha := addr.toNat_lt
  change BitVec.toNat s.instancePtr.heap + 65536 * capacity m < 2^47 at low
  simp only [UInt32.toNat_add,Bits.toNat,Bounds.sum,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem InFrame.access {writing : Bool} {ret : Nat}
    (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.access view.frame i d width writing) first () last)
    (image : view.image = im) (room : view.slots ≤ size/8)
    (out : Departures view ret stop) (ok : ScalarWidth width) (input : ws i = addr.toUInt64) :
    Quiet X y (if addr.toNat + d.toNat + width.toNat > st.mem.pages * 65536 then
        Returned m im X s h x st 2 []
      else fun z => ∃ t, Seen view (Interval.transfer i width writing) t () last ∧
        InFrame F st ws t.code.size z ∧
        (addr+d).toNat = addr.toNat+d.toNat ∧
        (z.a.gpr.get .rax).toNat = s.instancePtr.heap.toNat + (addr+d).toNat) := by
  subst im
  obtain ⟨_,_,_,_,_,load,add,test,br,ptr,move⟩ := seen.access
  obtain ⟨_,_,mark,_⟩ := out.bounds
  apply Quiet.after (r.getA load rfl room)
  rintro _ _ ⟨a,value⟩
  rw [input] at value
  apply Quiet.after (a.endAddress add rfl ok value)
  rintro _ _ ⟨b,sum,finish⟩
  apply Quiet.after (b.compareEnd test rfl finish)
  rintro _ _ ⟨c,rax,above⟩
  apply Quiet.after (c.jcc .above br rfl mark)
  rintro _ _ ⟨d,regs,_⟩
  split
  next bad =>
    rw [ite_eq_left (above.mpr bad)] at d
    exact Quiet.reaches (d.bounds out rfl mark) fun _ _ done => done
  next good =>
    rw [ite_eq_right (mt above.mp good)] at d
    apply Quiet.reaches (d.addBase ptr rfl)
    rintro _ _ ⟨endAt,address⟩
    obtain ⟨eq,exactAddr⟩ := effective r.1.data.limit (Nat.le_of_not_gt good) ok F.placed
    refine ⟨_,move,endAt,eq,?_⟩
    dsimp only
    rw [address,regs,rax,sum]
    exact exactAddr

#print axioms InFrame.access

end LeanExe.X86.Execution
