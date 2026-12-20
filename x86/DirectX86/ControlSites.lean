module

public import DirectX86.ControlParse

/-! Enumerate the instructions in all arms and loop bodies. A caller
must reserve every direct target the callee can reach in those arms. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control

def Region.segments : Region → Program
  | .plain p => p
  | .seq l r => l.segments ++ r.segments
  | .iterate g update => g ++ update.segments
  | .branch g l r => g ++ (l.segments ++ r.segments)

def Split.segments {p : Program} (s : Split p) := s.main.segments ++ s.rest

def hasCalls (p : Program) := p.any fun i => match i with
  | .call _ => true
  | _ => false

def combined (fn : Function) : Bool :=
  match parse 64 fn.body with
  | none => false
  | some s => match s.main with
    | .plain _ => false
    | _ => hasCalls s.segments

def sites (fn : Function) : Program :=
  match parse 64 fn.body with
  | none => []
  | some s => s.segments

end LeanExe.X86.Native.Control
