module

public import DirectX86.SseUnsignedFrame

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

open SSE Sim _root_.X86.Insn

variable {wide : Bool} {insn : Instr} {bytes : List UInt8} {op : ScalarOp wide}

variable {operand : Value wide}

theorem InFrame.limitTest {high : Bool} {bound : Nat}
    (lim : AtLimit (point wide (limitWord wide high)) bound)
    (here : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw (limitBytes wide high)) first () last)
    (image : view.image = im) (input : low y.f wide 0 = operand) :
    Quiet X y fun z => InFrame F st ws last.code.size z ∧
      low z.f wide 0 = operand ∧ low z.f wide 1 = point wide (limitWord wide high) ∧
      (Cond.aboveOrEqual.holds z.a.flags = true ↔ nan operand = false ∧ (bound : Int) ≤ scaled operand) := by
  subst im
  obtain ⟨code,pos⟩ := seen.raw
  rw [pos]
  refine (here.compareLimit code).mono ?_
  rintro z ⟨r,x0,x1,f,eq⟩
  exact ⟨r,x0.trans input,x1,by rw [eq,input]; exact flags_above _ lim f⟩

theorem InFrame.lowResult
    (here : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw (cvttBytes wide)) first () last)
    (image : view.image = im) (input : low y.f wide 0 = operand)
    (hx : decode wide operand = .finite false (magnitude operand))
    (lt : magnitude operand < threshold wide 63) :
    Quiet X y fun z => InFrame F st ws last.code.size z ∧
      z.a.gpr.get .rax = (UInt64.ofNat (whole operand)).toBitVec := by
  subst im
  obtain ⟨code,pos⟩ := seen.raw
  rw [pos]
  refine (here.truncate code (cvtt64 _)).mono ?_
  rintro z ⟨r,val,_⟩
  exact ⟨r,by rw [val,input]; exact lower_part hx lt⟩

theorem InFrame.highResult {middle : Builder}
    (here : InFrame F st ws first.code.size y)
    (sub : Seen view (Native.raw [FP.scalarPrefix wide,0x0f,0x5c,0xc1]) first () middle)
    (set : Seen view (Native.raw (cvttBytes wide ++ [0x48,0x0f,0xba,0xe8,63])) middle () last)
    (image : view.image = im) (input : low y.f wide 0 = operand)
    (offset : low y.f wide 1 = point wide (limitWord wide false))
    (hx : decode wide operand = .finite false (magnitude operand))
    (lo : threshold wide 63 ≤ magnitude operand) (hi : magnitude operand < threshold wide 64) :
    Quiet X y fun z => InFrame F st ws last.code.size z ∧
      z.a.gpr.get .rax = (UInt64.ofNat (whole operand)).toBitVec := by
  subst im
  obtain ⟨code,mid⟩ := sub.raw
  obtain ⟨endCode,pos⟩ := set.raw
  rw [mid] at endCode pos
  rw [pos]
  refine (here.reduceHigh code).thenDo ?_
  rintro u ⟨r,eq⟩
  refine (r.restoreHigh endCode).mono ?_
  rintro z ⟨r',val⟩
  exact ⟨r',by rw [val,eq,input,offset]; exact upper_part hx lo hi⟩

#print axioms InFrame.limitTest
#print axioms InFrame.highResult

end LeanExe.X86.Execution
