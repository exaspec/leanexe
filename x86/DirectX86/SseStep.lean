module

public import DirectX86.SseMove
public import DirectX86.BodyStep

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

open _root_.X86.User.WpEnv _root_.X86.User.Linux

theorem InFrame.withSIMD {f : SIMD} (here : InFrame F st ws p y) (std : f.standard) :
    InFrame F st ws p { y with f := f } := by
  obtain ⟨⟨back,data,world,admits,cells,sp,inst,vec,ret,df,_⟩,rip⟩ := here
  exact ⟨⟨back,data,world,admits,cells,sp,inst,vec,ret,df,std⟩,rip⟩

variable {bs : List UInt8} {insn : Instr}

theorem InFrame.fetch (here : InFrame F st ws p y)
    (code : Slice im p bs) (decoded : SSE.Encoded bs insn) :
    Fetches (fun _ _ _ => true) X.config X.footprint y.a y.v
      (bs.map UInt8.toBitVec) insn (pc s.code (p+bs.length)) := by
  have cells := here.1.cells
  have inside : p + bs.length ≤ (text im).length := by rw [text_size]; exact code.bound
  have limit := cells.low
  have addr : y.a.rip.toNat = s.code + p := by
    rw [here.2]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_,by rw [List.length_map]; omega,?_,?_,fun _ _ _ => rfl⟩
  · have held := (cells.text.drop p).take bs.length
    rw [text, ← List.map_drop, ← List.map_take, code.eq] at held
    rw [addr]
    exact held
  · intro j apx
    exact portableEncodingsDecode _ _ _ _ (Encode.extends_baseline (F.cpu j)) (feature_dialect.symm ▸ decoded : bs.map UInt8.toBitVec ∈
      portableEncodings (Encode.baseline .long64 processorFeatures) insn)
  · rw [List.length_map,here.2,pc,pc,← Nat.add_assoc]
    exact (BitVec.ofNat_add ..).symm

theorem InFrame.vectorOp {post : IntRegs → SIMD → Prop} (here : InFrame F st ws p y)
    (code : Slice im p bs) (decoded : SSE.Encoded bs insn)
    (act : SSE.Evaluates insn { y.a with rip := pc s.code (p+bs.length) } y.f post) :
    Sim.Quiet X y fun z => InFrame F st ws (p+bs.length) z ∧ post z.a z.f := by
  intro β host
  refine .compute (p := fun z => InFrame F st ws (p+bs.length) z ∧ post z.a z.f)
    (.single (here.fetch code decoded) ?_) (fun _ h => .done h)
  intro o j g env _ _ _ r ok regs
  refine (act (s := env) (x := ⟨g,y.v.mem,false⟩) ok regs here.1.fp).mono ?_
  rintro _ _ _ ⟨rfl,b,u,eq,keep,rip,df,std,hit⟩
  exact ⟨rfl,b,u,eq,(here.next keep df rip).withSIMD std,hit⟩

#print axioms InFrame.vectorOp

end LeanExe.X86.Execution
