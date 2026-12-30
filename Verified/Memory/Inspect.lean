module

public import Verified.Memory.Portable
public import Verified.ScalarNumeric

@[expose] public section

namespace Verified.Memory

open Wasm

/-- Inspect every instruction. Failure to prove portability stops extraction. -/
def scan (one : (i : Instruction) → Option (PLift (PortableOp i))) :
    (code : Program) → Option (PLift (Portable code))
  | [] => some ⟨Portable.nil⟩
  | i :: tail => do
    let first ← one i
    let rest ← scan one tail
    return ⟨Portable.cons first.down rest.down⟩

macro "mem_same_op" : tactic => `(tactic|
  (intro m n fuel host st s
   cases fuel <;> simp only [execOne.eq_def]))

/-- The bound is on nesting depth, independent of program length or execution
fuel. The default case rejects calls, global access and all memory operations,
including those in branches which the current input would never take. -/
def inspectOp : Nat → (i : Instruction) → Option (PLift (PortableOp i))
  | 0, _ => none
  | n + 1, .block ps rs body pt rt => do
    let h ← scan (inspectOp n) body
    return ⟨h.down.block ps rs pt rt⟩
  | n + 1, .loop ps rs body pt rt => do
    let h ← scan (inspectOp n) body
    return ⟨h.down.loop ps rs pt rt⟩
  | n + 1, .iff ps rs yes no pt rt => do
    let a ← scan (inspectOp n) yes
    let b ← scan (inspectOp n) no
    return ⟨a.down.iff b.down ps rs pt rt⟩
  | _ + 1, .localGet i => some ⟨⟨by mem_same_op, fun m => OneNoReturnCall.localGet m i⟩⟩
  | _ + 1, .localSet i => some ⟨⟨by mem_same_op, fun m => OneNoReturnCall.localSet m i⟩⟩
  | _ + 1, .localTee i => some ⟨⟨by mem_same_op, fun m => OneNoReturnCall.localTee m i⟩⟩
  | _ + 1, .constI64 x => some ⟨⟨by mem_same_op, fun m => OneNoReturnCall.constI64 m x⟩⟩
  | _ + 1, .const x => some ⟨⟨by mem_same_op, fun m => OneNoReturnCall.const m x⟩⟩
  | _ + 1, .br k => some ⟨⟨by mem_same_op, fun m => OneNoReturnCall.br m k⟩⟩
  | _ + 1, .br_if k => some ⟨⟨by mem_same_op, fun m => OneNoReturnCall.br_if m k⟩⟩
  | _ + 1, .eqzI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.eqzI64⟩⟩
  | _ + 1, .eqI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.eqI64⟩⟩
  | _ + 1, .neI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.neI64⟩⟩
  | _ + 1, .ltUI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.ltUI64⟩⟩
  | _ + 1, .leUI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.leUI64⟩⟩
  | _ + 1, .geUI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.geUI64⟩⟩
  | _ + 1, .ltSI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.ltSI64⟩⟩
  | _ + 1, .leSI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.leSI64⟩⟩
  | _ + 1, .extendUI32 => some ⟨⟨by mem_same_op, OneNoReturnCall.extendUI32⟩⟩
  | _ + 1, .wrapI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.wrapI64⟩⟩
  | _ + 1, .addI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.addI64⟩⟩
  | _ + 1, .subI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.subI64⟩⟩
  | _ + 1, .mulI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.mulI64⟩⟩
  | _ + 1, .divUI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.divUI64⟩⟩
  | _ + 1, .remUI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.remUI64⟩⟩
  | _ + 1, .andI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.andI64⟩⟩
  | _ + 1, .orI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.orI64⟩⟩
  | _ + 1, .xorI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.xorI64⟩⟩
  | _ + 1, .shlI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.shlI64⟩⟩
  | _ + 1, .shrUI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.shrUI64⟩⟩
  | _ + 1, .shrSI64 => some ⟨⟨by mem_same_op, OneNoReturnCall.shrSI64⟩⟩
  | _ + 1, .drop => some ⟨⟨by mem_same_op, OneNoReturnCall.drop⟩⟩
  | _ + 1, .ret => some ⟨⟨by mem_same_op, OneNoReturnCall.ret⟩⟩
  | _ + 1, .unreachable => some ⟨⟨by mem_same_op, OneNoReturnCall.unreachable⟩⟩
  | _ + 1, _ => none

def inspect (code : Program) : Option (PLift (Portable code)) :=
  scan (inspectOp 64) code

theorem of_inspect {code : Program} (ok : (inspect code).isSome = true) : Portable code :=
  ((inspect code).get ok).down

end Verified.Memory
