module

public import DirectX86.ControlRegion

/-! Recover structured regions directly from the input program. Every
successful decomposition carries its reconstruction equation, including
the argument order, branch depths and block types. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Slot

/-- A result can be supplied on different paths. Each leaf starts with
an empty expression stack and produces one word. -/
inductive Output where
  | word (p : Program)
  | exit (p : Program) (op : Instruction) (suffix : Program)
  | after (r : Region) (out : Output)
  | scope (inner : Output)
  | resume (inner : Output) (tail : Program)
  | branch (g : Program) (pred : Condition) (yes no : Output)

def Output.program : Output → Program
  | .word p => p
  | .exit p op suffix => p ++ op :: suffix
  | .after r out => r.program ++ out.program
  | .resume inner tail => inner.program ++ tail
  | .scope inner => [.block 0 1 inner.program [] [.i64]]
  | .branch g pred yes no => choice g yes.program no.program pred [.i64]

def Output.followed (inner : Output) : Program → Output
  | [] => inner
  | tail => .resume inner tail

theorem Output.followed_program (inner : Output) (tail : Program) :
    (inner.followed tail).program = inner.program ++ tail := by
  cases tail with
  | nil => exact (List.append_nil _).symm
  | cons => rfl

structure Split (p : Program) where
  main : Region
  last : Output
  eq : p = main.program ++ last.program

def Split.rest {p : Program} (s : Split p) := s.last.program

def Split.output {p : Program} (s : Split p) := Output.after s.main s.last

def Split.all {p : Program} (s : Split p) : { r : Region // p = r.program } :=
  ⟨.seq s.main (.plain s.rest), s.eq⟩

def scalarOp : Instruction → Bool
  | .i32ReinterpretF32 | .i64ReinterpretF64 | .f32ReinterpretI32 | .f64ReinterpretI64
  | .f32Abs | .f64Abs
  | .add | .and | .eq | .eqz | .ltU | .leU | .gtU | .geU | .extend8S
  | .f32Const _ | .f64Const _ => true
  | _ => false

def scalarData : Instruction → Bool
  | .const _ | .wrapI64 | .extendUI32 => true
  | op => scalarOp op

def linear (i : Instruction) := (Linear.parse i).isSome

structure Parts (p : Program) where
  first : Program
  rest : Program
  eq : p = first ++ rest

def parts (p : Program) : Parts p :=
  ⟨p.takeWhile linear, p.dropWhile linear, List.takeWhile_append_dropWhile.symm⟩

/-- A comparison used as data stays in the straight-line prefix.
A comparison immediately before a control transfer belongs to the guard. -/
def runParts : (p : Program) → Parts p
  | [] => ⟨[], [], rfl⟩
  | i :: .extendUI32 :: tail =>
    let ⟨pre, rest, split⟩ := runParts tail
    ⟨i :: .extendUI32 :: pre, rest, congrArg (i :: .extendUI32 :: ·) split⟩
  | i :: tail =>
    if (match i with | .call _ => true | _ => linear i || scalarData i) then
      let ⟨pre, rest, split⟩ := runParts tail
      ⟨i :: pre, rest, congrArg (i :: ·) split⟩
    else ⟨[], i :: tail, rfl⟩

structure LoopParts (p : Program) where
  guardCode : Program
  update : Program
  pred : Condition
  eq : p = cycleBody guardCode update pred

def splitLoop (p : Program) : Option (LoopParts p) := do
  let ⟨g, rest, eq⟩ := runParts p
  match h : rest with
  | op :: .br_if 1 :: tail =>
    let ⟨pred, check⟩ ← Condition.read op
    match last : tail.reverse with
    | .br 0 :: u =>
      return ⟨g, u.reverse, pred, by
        have endEq : tail = u.reverse ++ [.br 0] := by
          simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse last
        rw [eq, h, endEq, check]
        rfl⟩
    | _ => none
  | _ => none

/-- Depth bounds the search only. Exhaustion rejects the input. -/
def parse : Nat → (p : Program) → Option (Split p)
  | 0, _ => none
  | d+1, p => do
    let ⟨g, rest, eq⟩ := runParts p
    match h : rest with
    | [] => return ⟨.plain [], .word g, by rw [eq, h, List.append_nil]; rfl⟩
    | .ret :: tail => return ⟨.plain [], .exit g .ret tail, by rw [eq, h]; rfl⟩
    | .br i :: tail => return ⟨.plain [], .exit g (.br i) tail, by rw [eq, h]; rfl⟩
    | .block 0 1 inner [] [.i64] :: tail =>
      let s ← parse d inner
      return ⟨.plain g, Output.followed (.scope s.output) tail, by
        rw [Output.followed_program]
        have nested : inner = s.output.program := s.eq
        conv_lhs => rw [eq, h, nested]
        rfl⟩
    | op :: .iff 0 1 yes no [] [.i64] :: tail =>
      let ⟨pred, check⟩ ← Condition.read op
      let l ← parse d yes
      let r ← parse d no
      return ⟨.plain [], Output.followed (.branch g pred l.output r.output) tail, by
        rw [Output.followed_program]
        have left : yes = l.output.program := l.eq
        have right : no = r.output.program := r.eq
        conv_lhs => rw [eq, h, check, left, right]
        simp only [Region.program, Output.program, choice, List.nil_append, List.length_cons,
          List.length_nil, List.append_assoc, List.cons_append]⟩
    | op :: .iff 0 0 yes no [] [] :: tail =>
      let ⟨pred, check⟩ ← Condition.read op
      let ⟨l, left⟩ := (← parse d yes).all
      let ⟨r, right⟩ := (← parse d no).all
      let ⟨t, q, suffix⟩ ← parse d tail
      return ⟨.seq (.branch g l r pred) t, q, by
        rw [eq, h, check, left, right, suffix]
        simp only [Region.program, choice, List.length_nil, List.append_assoc, List.cons_append, List.nil_append]⟩
    | .loop 0 0 code [] [] :: tail =>
      match last : code.reverse with
      | .br_if 0 :: op :: rev =>
        let ⟨pred, check⟩ ← Condition.read op
        let ⟨body, .word test, source⟩ ← parse d rev.reverse | none
        let ⟨t, q, suffix⟩ ← parse d tail
        return ⟨.seq (.plain g) (.seq (.repeatWhile body test pred) t), q, by
          have parts : code = (body.program ++ test) ++ [pred.op, .br_if 0] := by
            have split : code = rev.reverse ++ [op, .br_if 0] := by
              simpa only [List.reverse_reverse, List.reverse_cons, List.append_assoc,
                List.cons_append, List.nil_append] using congrArg List.reverse last
            rw [split, source, check]
            rfl
          rw [eq, h, parts, suffix]
          simp only [Region.program, postLoop, List.append_assoc, List.cons_append, List.nil_append]⟩
      | _ => none
    | .block 0 0 [.loop 0 0 body [] []] [] [] :: tail =>
      let ⟨t, q, suffix⟩ ← parse d tail
      match splitLoop body with
      | some ⟨guardCode, update, pred, dec⟩ =>
        let ⟨u, up⟩ := (← parse d update).all
        return ⟨.seq (.plain g) (.seq (.iterate guardCode u pred) t), q, by
          rw [eq, h, dec, up, suffix]
          simp only [Region.program, whileLT, cycle, List.append_assoc, List.cons_append,
            List.nil_append]⟩
      | none =>
        let ⟨u, up⟩ := (← parse d [.loop 0 0 body [] []]).all
        return ⟨.seq (.plain g) (.seq (.scope u) t), q, by
          rw [eq, h, up, suffix]
          simp only [Region.program, List.append_assoc, List.cons_append, List.nil_append]⟩
    | .block 0 0 inner [] [] :: tail => do
      let ⟨t, q, suffix⟩ ← parse d tail
      let ⟨start, after, pieces⟩ := runParts inner
      match next : after with
      | op :: .br_if 0 :: rest =>
        let ⟨pred, check⟩ ← Condition.read op
        let ⟨part, middle⟩ := (← parse d rest).all
        return ⟨.seq (.plain g) (.seq (.guarded start part pred) t), q, by
          rw [eq, h, pieces, next, check, middle, suffix]
          simp only [Region.program, guarded, List.append_assoc, List.cons_append, List.nil_append]⟩
      | _ =>
        let ⟨part, middle⟩ := (← parse d inner).all
        return ⟨.seq (.plain g) (.seq (.scope part) t), q, by
          rw [eq, h, middle, suffix]
          simp only [Region.program, List.append_assoc, List.cons_append, List.nil_append]⟩
    | _ => none

#print axioms splitLoop
#print axioms parse

end LeanExe.X86.Native.Control
