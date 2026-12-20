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
  | .iterate g update _ => g ++ update.segments
  | .scope inner => inner.segments
  | .guarded g inner _ => g ++ inner.segments
  | .repeatWhile body g _ => body.segments ++ g
  | .branch g l r _ => g ++ (l.segments ++ r.segments)

def Output.segments : Output → Program
  | .word p => p
  | .exit p _ _ => p
  | .resume inner tail => inner.segments ++ tail
  | .after r t => r.segments ++ t.segments
  | .scope inner => inner.segments
  | .branch g _ l r => g ++ (l.segments ++ r.segments)

def Split.segments {p : Program} (s : Split p) := s.output.segments

def Split.structured {p : Program} (s : Split p) : Bool :=
  match s.main, s.last with
  | .plain _, .word _ => false
  | _, _ => true

def hasCalls (p : Program) := p.any fun i => match i with
  | .call _ => true
  | _ => false

def Region.usesLabels : Region → Bool
  | .scope _ | .guarded .. | .repeatWhile .. => true
  | .plain _ => false
  | .iterate _ r _ => r.usesLabels
  | .branch _ l r _ | .seq l r => l.usesLabels || r.usesLabels

def hasWiden (p : Program) := p.any fun i => match i with
  | .extendUI32 => true
  | _ => false

def combined (fn : Function) : Bool :=
  match parse 64 fn.body with
  | none => false
  | some s => match s.last with
    | .word _ => s.main.usesLabels || (s.structured && hasCalls s.segments) ||
      hasWiden s.segments || s.segments.any scalarOp
    | _ => true

/-- Typed bodies can have unrecognized word guards. Reserve calls in
both arms even when no word decomposition exists. -/
def nestedSites : Nat → Program → Program
  | 0, _ => []
  | d+1, p => p.flatMap fun op => match op with
    | .block _ _ b _ _ | .loop _ _ b _ _ => nestedSites d b
    | .iff _ _ a b _ _ => nestedSites d a ++ nestedSites d b
    | .call j => [.call j]
    | _ => []

def sites (fn : Function) : Program :=
  match parse 64 fn.body with
  | none => nestedSites 4096 fn.body
  | some s => s.segments

end LeanExe.X86.Native.Control
