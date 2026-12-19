module

public import DirectX86.ScalarRun

/-! Recover the scalar-loop proof from the source program and the
linked bytes. No compiler image or body proof is a caller obligation. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Link

def childArm (m : Wasm.Module) : Wasm.Program :=
  match ((core m)[7]? : Option Wasm.Instruction) with
  | some (.iff 0 0 child [] [] []) => child
  | _ => []

def maskOK (o e : Disk) (next : Nat) : Bool :=
  match locate o e .code with
  | some pos => e.agrees (pos+(next-1190)+86) 171 (maskBytes ++ ifBytes).toByteArray
  | none => false

def ScalarCertificate (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  Certificate src m o e start next ∧
  ∃ pos, locate o e .code = some pos ∧
    ∀ (base : Nat) (pre post : List Byte) (sp : U64) (n : Nat), 15 ≤ n →
    let l := slice e pos (next-1190) base pre post sp n
    ScalarCode l ∧ ScalarRun m l (core m)

theorem scalar_certificate {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (h : Certificate src m o e start next)
    (prog : core m = maskProgram (childArm m))
    (checked : maskOK o e next = true) : ScalarCertificate src m o e start next := by
  refine ⟨h, ?_⟩
  obtain ⟨_, _, pos, loc, rules⟩ := h
  simp only [maskOK, loc] at checked
  have eq := Disk.agrees_bytes checked
  rw [List.toList_data_toByteArray] at eq
  refine ⟨pos, loc, ?_⟩
  intro base pre post sp n room l
  have valid := (rules base pre post sp n room).1
  have shape : ScalarCode l := by
    refine ⟨e.bytes (pos+(next-1190)+86+171) 933, by simp [Disk.bytes], ?_⟩
    simp only [l, slice, e.split (pos+(next-1190)+86) 171 933, ← eq, List.append_assoc]
  refine ⟨shape, ?_⟩
  rw [prog]
  exact scalar_run valid shape _

#print axioms scalar_certificate

end LeanExe.X86.Loop
