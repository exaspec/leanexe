module

public import DirectX86.HeapBytes
public import DirectX86.InfoInstance
public import DirectX86.MappedWords

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.Demo Dispatch

variable {X : Setting} {v w : MachineView} {d r : Region}

theorem Heap.keep {mem : Wasm.Mem} (old : Heap X v d.base d.size mem)
    (h : Writes X r.contains v w) (sep : d.apart r) : Heap X w d.base d.size mem := by
  intro i hi k ok
  apply h.keep (old i hi k ok)
  rintro j ⟨lo, lt⟩
  apply sep.exclude
  change d.base + i ≤ j at lo
  change j < d.base + i + 1 at lt
  exact ⟨by omega, by omega⟩

end LeanExe.X86.Execution

namespace LeanExe.X86.Native.Object.Info

open _root_.X86 _root_.X86.User _root_.X86.Demo Execution Dispatch

def copy (base : Nat) (v : MachineView) (s : Segment) :=
  putBytes v (base+s.1) (Execution.raw s.2)

variable {X : Setting} {v : MachineView} {r : Region}

theorem copy_segments {segments : List Segment} {mem : Wasm.Mem}
    (start : Heap X v r.base r.size mem) (apart : v.kernel.space.Apart)
    (ok : ∀ s ∈ segments, s.1 + s.2.length ≤ r.size) :
    let w := segments.foldl (copy r.base) v
    Writes X r.contains v w ∧
      ∀ i, i < r.size → mapped X w (r.base+i) [(segments.foldl (copyAt i) (mem.bytes i)).toBitVec] := by
  induction segments generalizing v mem with
  | nil => exact ⟨.refl, start⟩
  | cons s ss ih =>
    have bound := ok s List.mem_cons_self
    have first : Writes X r.contains v (copy r.base v s) := by
      refine Writes.put apart ?_
      rw [raw_length]
      exact fun _ lo hi => ⟨by omega, by omega⟩
    obtain ⟨rest, final⟩ := ih (start.write apart bound)
      (by exact apart) (fun _ hs => ok _ (List.mem_cons_of_mem s hs))
    refine ⟨first.trans rest, ?_⟩
    intro i hi
    rw [List.foldl_cons, List.foldl_cons, copyAt_eq]
    exact final i hi

def Contents.fields (c : Contents) (l : Instance) (funds : U64) : List U64 :=
  [l.heap, Bits.ofNat 64 c.pages, Bits.ofNat 64 c.cap, l.globals, funds, l.dispatch]

def Contents.words (c : Contents) := c.globals.map (Bits.ofNat 64)

def Contents.install (c : Contents) (l : Instance) (funds : U64) (v : MachineView) : MachineView :=
  let a := putBytes v l.base.toNat ((c.fields l funds).flatMap Bits.toBytes)
  let b := putBytes a l.globals.toNat (c.words.flatMap Bits.toBytes)
  c.segments.foldl (copy l.heap.toNat) b

structure Fresh (m : Wasm.Module) (s : Site) (X : Setting) (v : MachineView) : Prop where
  apart : v.kernel.space.Apart
  context : Available X v s.context
  globals : Available X v (s.globals m)
  heap : Heap X v (s.heap m).base (s.heap m).size (Wasm.Mem.empty (memory m).pagesMin.toNat)

def touched (m : Wasm.Module) (s : Site) (i : Nat) :=
  ∃ r ∈ s.instancePtr.regions m, r.contains i

theorem touched.owned {m : Wasm.Module} {s : Site} {i : Nat}
    (hit : touched m s i) : s.owned m i := by
  obtain ⟨r, mem, atR⟩ := hit
  exact ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem), atR⟩

end LeanExe.X86.Native.Object.Info
