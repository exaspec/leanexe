module

public import DirectX86.Simulation
public import DirectX86.Execution
public import DirectX86.WordSum

/-! Repeated calls on an accumulator and an input word. The external
driver supplies each next ABI setup. The postcondition of each machine
call includes the remaining stream with the returned word as its seed. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

def pairWords (acc input : UInt64) : Words := fun i => if i = 0 then acc else input

def scan (f : UInt64 → UInt64 → UInt64) : UInt64 → List UInt64 → List UInt64
  | _, [] => []
  | seed, x :: xs => f seed x :: scan f (f seed x) xs

theorem scan_eq (f : UInt64 → UInt64 → UInt64) (seed : UInt64) (xs : List UInt64) :
    xs.scanl f seed = seed :: scan f seed xs := by
  induction xs generalizing seed with
  | nil => simp [scan]
  | cons x xs ih => rw [List.scanl_cons, ih, scan]

/-- Every returned word is present in slot zero and becomes the next
accumulator. Each call may use a different stack, return address,
argument buffer and host context. -/
def Drives (m : Wasm.Module) (fn : Wasm.Function) (idx : Nat) (e : Disk)
    (pos len size charge : Nat) (steps : Words → Nat) :
    UInt64 → List UInt64 → List UInt64 → Prop
  | _, [], outputs => outputs = []
  | _, _ :: _, [] => False
  | seed, x :: xs, y :: ys =>
    let words := pairWords seed x
    WordResult m idx 2 words y ∧
    ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start : Nat}
      {sp base p q balance low : U64} {caller scratch tmp : Words},
      MappedCall e pos len size (size/8) X a v start 2 sp base p q balance caller words scratch →
      Temporaries e pos len (extraWords m idx fn) X v start 2 sp base p q low tmp →
      Budget.restartSafe X.config → charge ≤ balance.toNat →
      Reaches X (fun b w =>
        Copy.Success X a v (caller 2).toBitVec p q balance low sp 2 words y b w ∧
        Drives m fn idx e pos len size charge steps y xs ys) (steps words) a v

theorem Executes.scan {m : Wasm.Module} {fn : Wasm.Function} {idx pos len size charge : Nat}
    {e : Disk} {f : UInt64 → UInt64 → UInt64}
    (machine : Executes m fn idx e pos len size charge)
    (arity : fn.numParams = 2)
    (spec : ∀ a x, WordResult m idx 2 (pairWords a x) (f a x)) :
    ∃ steps, ∀ seed xs,
      Drives m fn idx e pos len size charge steps seed xs (Link.scan f seed xs) := by
  obtain ⟨steps, run⟩ := machine
  refine ⟨steps, ?_⟩
  intro seed xs
  induction xs generalizing seed with
  | nil => simp [Link.scan, Drives]
  | cons x xs ih =>
    rw [Link.scan, Drives]
    refine ⟨spec seed x, ?_⟩
    intro X a v start sp base p q balance low caller scratch tmp ready space policy paid
    obtain ⟨y, source, _, native⟩ := run (pairWords seed x)
    rw [arity] at source
    have eq := source.unique (spec seed x)
    subst y
    exact (native ready space policy paid arity.le (by decide)).mono
      (fun _ _ returned => ⟨returned, ih _⟩)

def StreamAt (m : Wasm.Module) (fn : Wasm.Function) (i : Nat) (o e : Disk)
    (entries : Array Nat) (code : Nat) (f : UInt64 → UInt64 → UInt64) : Prop :=
  let idx := m.imports.length + i
  ∃ off, entries[idx]? = some off ∧
    let len := (entries[idx+1]?.getD (o.length 1)) - off
    let size := readWord o.text (off+34)
    let charge := readWord o.text (off+1)
    RejectsLinked e (code+off) len size charge ∧
    ∃ steps, ∀ seed xs,
      Drives m fn idx e (code+off) len size charge steps seed xs (scan f seed xs)

theorem CorrectAt.stream {m : Wasm.Module} {fn : Wasm.Function} {i code : Nat}
    {o e : Disk} {entries : Array Nat} {f : UInt64 → UInt64 → UInt64}
    (h : CorrectAt m o e entries code i fn) (arity : fn.numParams = 2)
    (spec : ∀ a x, WordResult m (m.imports.length+i) 2 (pairWords a x) (f a x)) :
    StreamAt m fn i o e entries code f := by
  obtain ⟨off, entry, _, _, reject, native⟩ := h
  exact ⟨off, entry, reject, native.scan arity spec⟩

#print axioms scan_eq
#print axioms Executes.scan
#print axioms CorrectAt.stream

end LeanExe.X86.Link

namespace LeanExe.X86.WordSum
open LeanExe.X86.Link

theorem step (seed x : UInt64) : WordResult source 0 2 (pairWords seed x) (seed + x) := by
  refine ⟨0, ?_⟩
  intro α fuel st env
  exact lower_run (n := 2) (fun i => pairWords seed x i.val) fuel source st env
    (index := 0) (e := .add (.param 0) (.param 1)) rfl

/-- The output at each position is the sum of the corresponding input
prefix, including the word at that position. Addition is modulo 2^64. -/
theorem prefix_sum (seed : UInt64) (xs : List UInt64) (i : Nat) (lt : i < xs.length) :
    (scan (· + ·) seed xs)[i]? = some ((xs.take (i+1)).foldl (· + ·) seed) := by
  induction xs generalizing seed i with
  | nil => simp at lt
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [scan, List.getElem?_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih _ _ (by simpa using lt)

theorem stream_of_compilation {src : ByteArray} {o e : Disk}
    (h : Artifacts src source o e) (size : o.size < 2^64)
    (compiled : Native.Object.compilePure src = .ok o.contents) :
    ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
      StreamAt source fn 0 o e entries code (· + ·) := by
  obtain ⟨_, entries, code, table, loc, all⟩ := h.all_calls size compiled
  exact ⟨entries, code, table, loc, (all 0 fn rfl).stream rfl step⟩

#print axioms stream_of_compilation
#print axioms step
#print axioms prefix_sum

end LeanExe.X86.WordSum
