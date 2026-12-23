module

public import DirectX86.ControlEdges
public import DirectX86.ControlRun

/-! The direct emitter copies a carried word before jumping when its
destination slot differs. Conditional transfers skip both on zero. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

inductive Move where
  | stay
  | copy (src dst : Nat)

def Move.width : Move → Nat
  | .stay => 0
  | .copy .. => 16

def Move.apply (ws : Words) : Move → Words
  | .stay => ws
  | .copy src dst => put ws dst (ws src)

def Move.check (text : List Byte) (off n : Nat) : Move → Bool
  | .stay => true
  | .copy src dst => src < n && dst < n && checkFill text off dst (.localWord src)

def transferOK (text : List Byte) (n off dst : Nat) (mv : Move) : Bool :=
  mv.check text off n && jmpOK text (off+mv.width) dst

variable {X : Setting} {base n off slot dst : Nat} {sp : U64} {text : List Byte}
  {a : IntRegs} {v : MachineView} {ws : Words} {mv : Move}

def Arrived (X : Setting) (base : Nat) (text : List Byte) (sp : U64) (n : Nat) (ws : Words)
    (dst : Nat) (a : IntRegs) (v : MachineView) : Assertion :=
  fun b w => At X base text sp n ws dst b w ∧ Keeps a b ∧ Outside X sp n v w

theorem transfer (atPC : At X base text sp n ws off a v)
    (ok : transferOK text n off dst mv = true) :
    Path X (Arrived X base text sp n (mv.apply ws) dst a v) a v := by
  simp only [transferOK, Bool.and_eq_true] at ok
  cases mv with
  | stay =>
    refine .more (jump atPC ok.2) ?_
    rintro b w ⟨land, regs, rfl⟩
    exact .done ⟨land, fun _ _ _ => by rw [regs], .refl⟩
  | copy src dest =>
    simp only [Move.check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨srcOK, dstOK⟩, moveOK⟩, jumpOK⟩ := ok
    refine .more (fillFramed (arg := .localWord src) atPC srcOK dstOK moveOK) ?_
    rintro b w ⟨step, kept, same⟩
    refine .more (jump step jumpOK) ?_
    rintro c z ⟨land, regs, rfl⟩
    exact .done ⟨land, fun g l r => by rw [regs]; exact kept g l r, same⟩

variable {α : Type} {m : Module} {host : HostEnv α} {fuel label : Nat} {st : Store α}
  {s : Locals} {Q : Post α} {vs : List Value} {x : UInt32}

theorem br (atPC : At X base text sp n ws off a v)
    (ok : transferOK text n off dst mv = true)
    (land : ∀ b w, Arrived X base text sp n (mv.apply ws) dst a v b w →
      Q (.Break label st s) b w) :
    Follows X (execOne (fuel+1) m st s (.br label) host) Q a v := by
  rw [execOne.eq_def]
  exact fun _ => (transfer atPC ok).bind fun b w h => .done (land b w h)

theorem ret (atPC : At X base text sp n ws off a v)
    (ok : transferOK text n off dst mv = true)
    (land : ∀ b w, Arrived X base text sp n (mv.apply ws) dst a v b w →
      Q (.Return st s.values) b w) :
    Follows X (execOne (fuel+1) m st s .ret host) Q a v := by
  rw [execOne.eq_def]
  exact fun _ => (transfer atPC ok).bind fun b w h => .done (land b w h)

theorem br_if (atPC : At X base text sp n ws off a v)
    (lt : slot < n) (value : ws slot = x.toUInt64) (top : s.values = .i32 x :: vs)
    (check : testOK text off slot (off+21+mv.width) = true)
    (ok : transferOK text n (off+16) dst mv = true)
    (skip : x = 0 → ∀ b w, Arrived X base text sp n ws (off+21+mv.width) a v b w →
      Q (.Fallthrough st {s with values := vs}) b w)
    (take : x ≠ 0 → ∀ b w, Arrived X base text sp n (mv.apply ws) dst a v b w →
      Q (.Break label st {s with values := vs}) b w) :
    Follows X (execOne (fuel+1) m st s (.br_if label) host) Q a v := by
  intro _
  refine .more (branch atPC lt value check) ?_
  rintro b w ⟨here, keep, rfl⟩
  by_cases z : x = 0
  · rw [ite_eq_left z] at here
    simp only [execOne.eq_def, top, z]
    exact .done (skip z b w ⟨here, keep, .refl⟩)
  · rw [ite_eq_right z] at here
    refine (transfer here ok).bind ?_
    rintro c u ⟨arr, kept, same⟩
    have result := take z c u ⟨arr, keep.trans kept, same⟩
    simp only [execOne.eq_def, top]
    exact .done result

#print axioms transfer
#print axioms br
#print axioms br_if
#print axioms ret

end LeanExe.X86.Native.Control
