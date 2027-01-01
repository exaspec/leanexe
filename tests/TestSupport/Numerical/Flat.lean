module

public import TestSupport.Numerical.Depth

@[expose] public section

open Wasm

namespace Performance.Depth

def scan (n : Nat) (a : Facts) (one : (op : Instruction) → Option (PLift (Step n a op))) :
    (p : Program) → Option (PLift (Covers n a a p))
  | [] => some ⟨empty a n⟩
  | i :: r => do
    let op ← one i
    let rest ← scan n a one r
    return ⟨op.down.cons rest.down⟩

local macro "depth_plain" : tactic => `(tactic|
  (rintro (_|f) hf m st l env pre
   · omega
   simp only [execOne.eq_def]
   repeat' split
   all_goals first | exact pre | trivial))

def check (a : Facts) : (n : Nat) → (op : Instruction) → Option (PLift (Step n a op))
  | 0, _ => none
  | n+1, .block pa ra body pt rt => do
    let someBody ← scan n a (check a n) body
    return ⟨block someBody.down pa ra pt rt⟩
  | n+1, .iff pa ra yes no pt rt => do
    let fst ← scan n a (check a n) yes
    let snd ← scan n a (check a n) no
    return ⟨branch fst.down snd.down pa ra pt rt⟩
  | n+1, .localSet i => if h : writable a i then some ⟨(assign h n).1⟩ else none
  | n+1, .localTee i => if h : writable a i then some ⟨(assign h n).2⟩ else none
  | _+1, .localGet _ => some ⟨by depth_plain⟩
  | _+1, .constI64 _ => some ⟨by depth_plain⟩
  | _+1, .const _ => some ⟨by depth_plain⟩
  | _+1, .globalGet _ => some ⟨by depth_plain⟩
  | _+1, .globalSet _ => some ⟨by depth_plain⟩
  | _+1, .memorySize => some ⟨by depth_plain⟩
  | _+1, .memoryGrow => some ⟨by depth_plain⟩
  | _+1, .load64 _ => some ⟨by depth_plain⟩
  | _+1, .store64 _ => some ⟨by depth_plain⟩
  | _+1, .unreachable => some ⟨by depth_plain⟩
  | _+1, .addI64 => some ⟨by depth_plain⟩
  | _+1, .subI64 => some ⟨by depth_plain⟩
  | _+1, .mulI64 => some ⟨by depth_plain⟩
  | _+1, .divUI64 => some ⟨by depth_plain⟩
  | _+1, .remUI64 => some ⟨by depth_plain⟩
  | _+1, .shlI64 => some ⟨by depth_plain⟩
  | _+1, .eqI64 => some ⟨by depth_plain⟩
  | _+1, .eqzI64 => some ⟨by depth_plain⟩
  | _+1, .neI64 => some ⟨by depth_plain⟩
  | _+1, .ltUI64 => some ⟨by depth_plain⟩
  | _+1, .geUI64 => some ⟨by depth_plain⟩
  | _+1, .eq => some ⟨by depth_plain⟩
  | _+1, .eqz => some ⟨by depth_plain⟩
  | _+1, .wrapI64 => some ⟨by depth_plain⟩
  | _+1, .extendUI32 => some ⟨by depth_plain⟩
  | _+1, .f32Const _ => some ⟨by depth_plain⟩
  | _+1, .f32Add => some ⟨by depth_plain⟩
  | _+1, .f32Sub => some ⟨by depth_plain⟩
  | _+1, .f32Mul => some ⟨by depth_plain⟩
  | _+1, .f32Div => some ⟨by depth_plain⟩
  | _+1, .f32Sqrt => some ⟨by depth_plain⟩
  | _+1, .f32ReinterpretI32 => some ⟨by depth_plain⟩
  | _+1, .i32ReinterpretF32 => some ⟨by depth_plain⟩
  | _+1, _ => none

def flat (n : Nat) (a : Facts) := scan n a (check a n)

theorem straight {p : Program} (n : Nat) (a : Facts) (ok : (flat n a p).isSome = true) :
    Covers n a a p := ((flat n a p).get ok).down

#print axioms straight

end Performance.Depth
