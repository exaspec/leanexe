module

public import DirectX86.GuardCalc
public import DirectX86.GuardBranch

/-! A comparison and a conditional branch at a counted loop header. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def check (bytes : List Byte) (atByte i extra : Nat) : Bool :=
  compareOK bytes atByte i && branchOK bytes (atByte+33) i extra

theorem inside {bytes : List Byte} {i extra : Nat} (h : check bytes 0 i extra = true)
    (pre post : List Byte) :
    check (pre ++ (bytes ++ post)) pre.length i extra = true := by
  simp only [check, compareOK, compareCode, branchOK, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,⟨⟨⟨g,h⟩,i⟩,j⟩⟩ := h
  exact ⟨⟨⟨⟨⟨⟨matches_inside a pre post, matches_inside b pre post⟩, matches_inside c pre post⟩,
    matches_inside d pre post⟩, matches_inside e pre post⟩, matches_inside f pre post⟩,
    ⟨⟨matches_inside g pre post, matches_inside h pre post⟩, matches_inside i pre post⟩,
    matches_inside j pre post⟩

def Decides (n : Nat) (ws : Words) (i extra : Nat) (bytes : List UInt8) : Prop :=
  ∀ (X : Setting) (start : Nat) (sp : U64) (r : IntRegs) (v : MachineView)
    (pre post : List Byte),
    let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
    let x := ge (ws i) (ws (i+1))
    extra ≤ post.length →
    At X start code sp n ws pre.length r v →
    Reaches X (fun b w => At X start code sp n (compared ws i)
      (after (pre.length+33) extra x) b w ∧ Keeps r b ∧ Outside X sp n v w)
      (cost x+6) r v

theorem decides {n i extra : Nat} {ws : Words} {bytes : List UInt8}
    (room : i+1 < n) (length : bytes.length = 54)
    (ok : check (bytes.map UInt8.toBitVec) 0 i extra = true) :
    Decides n ws i extra bytes := by
  intro X start sp r v pre post code x fits init
  have enc := inside ok pre post
  simp only [check, Bool.and_eq_true] at enc
  refine (compare_at init room enc.1).bind ?_
  rintro c u ⟨atC, regs, out⟩
  have val : compared ws i i = x.toUInt64 := by simp [compared, put, x]
  have bound : pre.length+33+21+extra ≤ code.length := by
    simp only [code, List.length_append, List.length_map, length]
    omega
  refine (choose atC (by omega) val enc.2 bound).mono ?_
  rintro b w ⟨atB, keep, same⟩
  subst w
  exact ⟨atB, regs.trans keep, out⟩

theorem condition {α : Type} (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α)
    (env : Wasm.HostEnv α) (s : Wasm.Locals) (a b : UInt64) (rest : Wasm.Program) :
    Wasm.exec (fuel+1) m st {s with values := .i64 b :: .i64 a :: s.values}
      (.geUI64 :: .br_if 1 :: rest) env =
      if ge a b = 0 then Wasm.exec (fuel+1) m st s rest env else .Break 1 st s := by
  by_cases done : a ≥ b
  · simp only [Wasm.exec, Wasm.execOne.eq_def, ge, done, ↓reduceIte]
    rfl
  · simp only [Wasm.exec, Wasm.execOne.eq_def, ge, done, ↓reduceIte]

#print axioms decides
#print axioms condition

end LeanExe.X86.Loop
