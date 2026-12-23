module

public import DirectX86.Bounds
public import DirectX86.Interval

/-! The same guard decides the native branch and the Talos load.
Each path records the exact next program counter and machine state. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def jump (d : U64) : Instr := .branch (.jcc .above .b64 d)

def guards (bytes : List Byte) (i : Nat) (d : U64) : Bool :=
  matchesOp bytes i 3 cmp && matchesOp bytes (i+3) 6 (jump d)

def nextPC (start i : Nat) (d : U64) (a off : UInt32) (width : UInt8) (pages : Nat) : U64 :=
  if a.toNat + off.toNat + width.toNat > pages * 65536 then pc start (i+9) + d
  else pc start (i+9)

/-- Fetch and run the last two instructions of the check, in a larger
code image. No assumptions on the incoming flags are required. -/
theorem route {X : Setting} {v : MachineView} {r : IntRegs} {bytes : List Byte}
    {start i pages : Nat} {d : U64} {a off : UInt32} {width : UInt8}
    (code : PointsTo v.kernel.space X.footprint v.mem .execute start bytes)
    (low : start + bytes.length < 2^47) (ok : guards bytes i d = true)
    (target : (pc start (i+9) + d).toNat < 2^47)
    (rip : r.rip = pc start i) (fits : pages ≤ 65536)
    (left : r.gpr.get .rcx = endAddr a off width)
    (right : r.gpr.get .rdx = limit pages) :
    Reaches X (fun b w => w = v ∧ b = {r with
      rip := nextPC start i d a off width pages
      flags := compareFlags (endAddr a off width) (limit pages) r.flags}) 2 r v := by
  simp only [guards, Bool.and_eq_true] at ok
  refine Slot.step code low ok.1 rip fun _ _ _ _ _ => compares ?_
  refine Slot.step code low ok.2 rfl fun _ _ _ _ _ => .jcc target (fun yes => ?_) fun no => ?_
  · change Cond.above.holds (compareFlags (r.gpr.get .rcx) (r.gpr.get .rdx) r.flags) = true at yes
    rw [left, right, taken a off width fits] at yes
    rw [Reaches, nextPC, ite_eq_left yes]
    exact ⟨rfl, by simp only [left, right]⟩
  · change Cond.above.holds (compareFlags (r.gpr.get .rcx) (r.gpr.get .rdx) r.flags) = false at no
    rw [left, right] at no
    have safe := mt (taken a off width fits r.flags).mpr (by rw [no]; decide)
    rw [Reaches, nextPC, ite_eq_right safe]
    exact ⟨rfl, by simp only [left, right]⟩

theorem load64 {α : Type} (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α)
    (s : Wasm.Locals) (env : Wasm.HostEnv α) (rest : Wasm.Program) (a off : UInt32)
    (fits : st.mem.pages ≤ 65536) (f : Flags) :
    Wasm.exec (fuel+1) m st {s with values := .i32 a :: s.values} (.load64 off :: rest) env =
    if Cond.above.holds (compareFlags (endAddr a off 8) (limit st.mem.pages) f) then
      .Trap st "out of bounds memory access"
    else Wasm.exec (fuel+1) m st
      {s with values := .i64 (st.mem.read64 (a+off)) :: s.values} rest env := by
  simp only [Wasm.exec, Wasm.execOne.eq_def, taken a off 8 fits, show (8 : UInt8).toNat = 8 from rfl]
  by_cases bad : a.toNat + off.toNat + 8 > st.mem.pages * 65536 <;> simp only [bad, ↓reduceIte]

#print axioms route
#print axioms load64

end LeanExe.X86.Bounds
