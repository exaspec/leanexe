module

public import DirectX86.SysResolved
public import DirectX86.Attempts

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {sys : System} {X : Setting} {s : Site} {im : Native.Image} {m : Wasm.Module}
    {x y : Machine} {st t : Wasm.Store Guest} {args vs : List Wasm.Value} {idx : Nat}
    {v w : MachineView} {rc : UInt32} {op : Operation}

def exitArea (i : Nat) := exitWord ≤ i ∧ i < exitWord+4
def changing (m : Wasm.Module) (s : Site) (i : Nat) :=
  exitArea i ∨ s.args.contains i ∨ (s.heap m).contains i

def HostWrites (m : Wasm.Module) (s : Site) (X : Setting) (v w : MachineView) :=
  Writes X (changing m s) v {w with trace := v.trace}

abbrev IsStart (sys : System) (m : Wasm.Module) (im : Native.Image) (X : Setting)
    (s : Site) (idx : Nat) (st : Wasm.Store Guest) (args : List Wasm.Value) (x : Machine) :=
  Start m im X s (sys.host X) idx st args x

variable {r : Execution.Region}

theorem separate (start : IsStart sys m im X s idx st args x)
    (mem : r ∈ s.regions m im) (arg : r.apart s.args) (heap : r.apart (s.heap m)) :
    clear (changing m s) r := by
  rintro i hit (output|slot|byte)
  · exact start.2.2.2.2 r mem i hit.1 hit.2 (.inr output)
  · exact arg.exclude hit slot
  · exact heap.exclude hit byte

theorem HostWrites.header (writes : HostWrites m s X x.v w)
    (start : IsStart sys m im X s idx st args x) {p wordValue}
    (old : word X x.v p wordValue)
    (inContext : s.instancePtr.base.toNat ≤ p ∧ p+8 ≤ s.instancePtr.base.toNat+48) :
    word X w p wordValue := by
  have pl := start.1.placed
  have safe := separate (r := s.context) start
    (by simp [Site.regions, Site.context, Instance.regions])
    (pl.args (by simp)).symm (pl.context (by simp))
  refine Writes.word (w := {w with trace := x.v.trace}) writes old ?_
  intro i here
  apply safe
  simp only [Execution.Region.contains, Site.context] at here ⊢
  omega

theorem HostWrites.table (writes : HostWrites m s X x.v w)
    (start : IsStart sys m im X s idx st args x) {i : Nat} {val}
    (found : st.globals.globals[i]? = some val) :
    ∃ u, Represents u val ∧ word X w (s.instancePtr.globals.toNat + 8*i) u := by
  have pl := start.1.placed
  have safe := separate (r := s.globals m) start
    (by simp [Site.regions, Site.globals, Instance.regions])
    (pl.args (by simp)).symm pl.heap
  obtain ⟨u, rep, data⟩ := start.1.data.global _ _ found
  refine ⟨u, rep, Writes.word (w := {w with trace := x.v.trace}) writes data ?_⟩
  have lt := (List.getElem?_eq_some_iff.mp found).1
  rw [start.1.data.toShape.length] at lt
  intro j here
  apply safe
  simp only [Execution.Region.contains, Site.globals] at here ⊢
  omega

theorem HostWrites.data (writes : HostWrites m s X x.v w)
    (start : IsStart sys m im X s idx st args x) (shape : Shape m t)
    (pages : t.mem.pages = st.mem.pages) (globals : t.globals = st.globals)
    (heap : Heap X w s.instancePtr.heap.toNat (65536 * capacity m) t.mem) :
    Data m X s.instancePtr t w s.budget := by
  have d := start.1.data
  refine ⟨shape, writes.header start d.base (by omega), ?_,
    writes.header start d.cap (by omega), writes.header start d.table (by omega),
    writes.header start d.funds (by omega), writes.header start d.callback (by omega),
    ?_, heap⟩
  · rw [pages]
    exact writes.header start d.pages (by omega)
  · rw [globals]
    exact fun i val found => writes.table start found

theorem HostWrites.kept (writes : HostWrites m s X v w) :
    Kept m X s (sys.host X) v w := by
  intro k p bs old outside apart
  refine Writes.keep writes old ?_
  rintro i here (output|slot|byte)
  · exact outside i here.1 here.2 (.inr output)
  · exact (apart s.args (by simp)).exclude here slot
  · exact (apart (s.heap m) (by simp [Instance.regions, Site.heap])).exclude here byte

theorem HostWrites.installed (writes : HostWrites m s X x.v w)
    (start : IsStart sys m im X s idx st args x) : Execution.Installed X w s im := by
  have text := start.1.placed.text
  refine Writes.keep writes start.1.code ?_
  rw [List.length_map, Array.length_toList]
  rintro i here (output|slot|byte)
  · exact start.2.2.2.2 _ List.mem_cons_self i here.1 here.2 (.inr output)
  · exact text i here ⟨s.args, by simp [Site.data], slot⟩
  · exact text i here ⟨s.heap m, by simp [Site.data, Site.heap, Instance.regions], byte⟩

theorem HostWrites.resume (writes : HostWrites m s X x.v w)
    (start : IsStart sys m im X s idx st args x) (code : HostCode X w) :
    Resume X s x.a w := by
  have pl := start.1.placed
  have safe := separate (r := s.stack) start (by simp [Site.regions])
    (pl.stack (by simp)) (pl.stack (by simp))
  refine ⟨start.1.rsp, pl.top, pl.call, pl.returnOK,
    Writes.keep writes (start.1.saved .read (.inl rfl)) ?_, code⟩
  have room := pl.room
  intro i here
  apply safe
  change s.stackTop-8 ≤ i ∧ i < s.stackTop-8+8 at here
  simp only [Site.stack, Execution.Region.contains]
  omega

#print axioms HostWrites.data
#print axioms HostWrites.resume

end LeanExe.X86.StaticSum
