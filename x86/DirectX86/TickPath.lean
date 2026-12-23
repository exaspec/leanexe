module

public import DirectX86.Tick
public import DirectX86.InfoMemory
public import DirectX86.TotalCall

@[expose] public section

namespace LeanExe.X86.Tick
open Wasm Wasm.SmallStep Execution

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

inductive Mode
  | recur
  | loop

def counter (n : Nat) : UInt64 := UInt64.ofNat n

def state (n : Nat) : Store Unit :=
  { Native.Object.Info.initial sample () with globals := ⟨[.i64 (counter n)]⟩ }

def request (n : Nat) : Request Unit := ⟨0, state n, [.i64 (counter n)]⟩

def emit (i : Nat) : List (Request Unit) :=
  if i % 4 = 1 then [request (i/4)] else []

def suspended : CallFrame := ⟨⟨[], [], []⟩, [], 0, [], [], ⟨0⟩⟩

def Mode.ctrl : Mode → List ControlFrame
  | .recur => []
  | .loop => [⟨.loop, 0, 0, cycleCode (.br 0), [], []⟩]

def Mode.depth : Mode → Nat → Nat
  | .recur, n => n
  | .loop, _ => 0

def Mode.last : Mode → Wasm.Instruction
  | .recur => .call 1
  | .loop => .br 0

def frame : Activation := ⟨32, false⟩

def scene (m : Mode) (n p : Nat) : Source Unit :=
  let values : List Value := match p with
    | 1 => [.i64 (counter n)]
    | 2 => [.i64 (counter (n+1))]
    | _ => []
  let st := state (if p = 3 then n+1 else n)
  let code := (cycleCode m.last).drop p
  let thread : ThreadState Unit :=
    ⟨⟨[], [], values⟩, code, 0, [], m.ctrl, List.replicate (m.depth n) suspended⟩
  ⟨⟨.running thread, ⟨⟨#[⟨sample, host.env, #[]⟩], ⟨0⟩⟩, st⟩⟩,
    frame :: List.replicate (m.depth n) frame⟩

def path (m : Mode) (i : Nat) := scene m (i/4) (i%4)

variable {im : Native.Image} (m : Mode) (n : Nat)

theorem read : Move sample im (scene m n 0) [] (scene m n 1) := by
  exact .step (k := .instruction (.globalGet 0)) (stepChecked?_sound rfl)

theorem next : Move sample im (scene m n 1) [request n] (scene m n 2) := by
  have inc : counter (n+1) = counter n + 1 := by simp [counter, UInt64.ofNat_add]
  simp only [scene, inc]
  exact .step (k := .host 0) (stepChecked?_sound rfl)

theorem write : Move sample im (scene m n 2) [] (scene m n 3) := by
  exact .step (k := .instruction (.globalSet 0)) (stepChecked?_sound rfl)

theorem jump (cost : charge sample im 1 = 32) :
    Move sample im (scene m n 3) [] (scene m (n+1) 0) := by
  cases m with
  | loop => exact .step (k := .instruction (.br 0)) (stepChecked?_sound rfl)
  | recur =>
    have alloc : allocate sample im 1 = frame := by rw [allocate, cost]; rfl
    have run := Move.step (m := sample) (im := im) (a := (scene .recur n 3).config)
      (b := (scene .recur (n+1) 0).config) (stack := (scene .recur n 3).frames)
      (k := .instruction (.call 1)) (stepChecked?_sound rfl)
    simp only [scene, Mode.depth, List.replicate_succ, live, nested, frame, List.head?_cons,
      Option.any, Bool.false_eq_true, ↓reduceIte, alloc] at run ⊢
    exact run

theorem advance (cost : charge sample im 1 = 32) (i : Nat) :
    Move sample im (path m i) (emit i) (path m (i+1)) := by
  unfold path emit
  have options : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  rcases options with h|h|h|h
  · rw [h, show (i+1)/4 = i/4 by omega, show (i+1)%4 = 1 by omega]
    exact read m _
  · rw [h, show (i+1)/4 = i/4 by omega, show (i+1)%4 = 2 by omega]
    exact next m _
  · rw [h, show (i+1)/4 = i/4 by omega, show (i+1)%4 = 3 by omega]
    exact write m _
  · rw [h, show (i+1)/4 = i/4+1 by omega, show (i+1)%4 = 0 by omega]
    exact jump m _ cost

theorem charges (i : Nat) : (path m i).charges.sum = 32 * (m.depth (i/4) + 1) := by
  simp [Source.charges, path, scene, frame, List.map_replicate,
    List.sum_replicate, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem events : interval emit 0 (4*n) = (List.range n).map request := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, interval.snoc, interval.snoc, interval.snoc, interval.snoc, ih,
      List.range_succ, List.map_append, List.map_singleton]
    simp [emit, Nat.mul_add_div, Nat.add_mod]

#print axioms advance
#print axioms events

end LeanExe.X86.Tick
