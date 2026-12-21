module

public import DirectX86.Runtime
public import DirectX86.Frame

@[expose] public section

/-! Share the proved register code with the module compiler. Limit inlining
before building the tree, since a callee can duplicate its arguments. Other
functions retain the ordinary control-flow translation. -/

open Wasm X86.Demo

namespace LeanExe.X86.Native

def smallBody (m : Module) (index n : Nat) : Bool := Id.run do
  if !m.imports.isEmpty || n > 3 then return false
  let some f := m.funcs[index]? | return false
  if f.numParams != n || f.body.length > 64 || f.locals.length > 16 then return false
  let mut calls := 0
  for i in f.body do
    if let .call k := i then
      calls := calls + 1
      let some g := m.funcs[k]? | return false
      if calls > 2 || g.body.length > 12 then return false
  return true

def selected (m : Module) (index n : Nat) : Option (Runtime.Tree n) :=
  if smallBody m index n then Runtime.lowerFunction m index n else none

variable {n : Nat}

/-- Maximum number of additional live stack words. The instruction order
is right then left, and for a decision it is no, yes, then test. -/
def peak : Runtime.Tree n → Nat
  | .arg _ | .const _ => 0
  | .un _ x => peak x
  | .bin _ a b => max (peak b) (1 + peak a)
  | .selectNegative test yes no => max (peak no) (max (1 + peak yes) (2 + peak test))

def bodyBytes (t : Runtime.Tree n) : List UInt8 :=
  (assemble t.code).map UInt8.ofBitVec

variable {B : Type} [TextBuffer B]

def loadArgs (n : Nat) : Emit B Unit := do
  if n > 0 then raw [0x48,0x8b,0x3c,0x24]      -- mov rdi,[rsp]
  if n > 1 then raw [0x48,0x8b,0x74,0x24,8]    -- mov rsi,[rsp+8]
  if n > 2 then raw [0x48,0x8b,0x54,0x24,16]   -- mov rdx,[rsp+16]

def registerBody (f : Frame) (t : Runtime.Tree n) : Emit B Unit := do
  loadArgs n
  raw (bodyBytes t)
  saveA f.locals.length
  leave f (peak t)

end LeanExe.X86.Native
