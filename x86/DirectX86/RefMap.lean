module

public import DirectX86.RefReady

/-! Use only the initial permissions and values to justify later reads
and writes. The list records the previous heap destinations. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {X : Setting} {l : Layout} {base ctx p val : U64}
  {v w u : MachineView} {past : List U64} {pages : Nat}

def Fresh (l : Layout) (past : List U64) (p : U64) : Prop :=
  Separate l.sp l.n p ∧ ∀ q ∈ past, Separate q 1 p

def Retains (X : Setting) (l : Layout) (past : List U64) (v w : MachineView) : Prop :=
  ∀ p (word : U64) k, Fresh l past p →
    PointsTo v.kernel.space X.footprint v.mem k p.toNat word.toBytes →
    PointsTo w.kernel.space X.footprint w.mem k p.toNat word.toBytes

theorem Retains.update (h : Retains X l past v w)
    (write : Update X l.sp l.n p val w u) : Retains X l (p :: past) v u := by
  intro q word k fresh data
  exact write.keep (h q word k ⟨fresh.1, fun t mt => fresh.2 t (.tail _ mt)⟩ data)
    fresh.1 (fresh.2 p (.head _))

theorem Retains.read (h : Retains X l past v w) (fresh : Fresh l past p)
    (data : Readable X v p val) : Readable X w p val :=
  ⟨data.1, data.2.1, h p val .read fresh data.2.2⟩

structure Initial (X : Setting) (l : Layout) (past : List U64) (v : MachineView)
    (ctx base : U64) (pages : Nat) : Prop where
  count : Readable X v (ctx+8) (BitVec.ofNat 64 pages)
  ptr : Readable X v ctx base
  countFree : Fresh l past (ctx+8)
  baseFree : Fresh l past ctx

theorem Initial.external (h : Initial X l past v ctx base pages)
    (kept : Retains X l past v w) {addr : U64} {word : UInt64}
    (data : Readable X v (addr+base) word.toBitVec) (free : Fresh l past (addr+base)) :
    External X w ctx addr l.sp l.n pages word :=
  ⟨kept.read h.countFree h.count, h.countFree.1, h.baseFree.1, base,
    kept.read h.baseFree h.ptr, free.1, kept.read free data⟩

theorem Initial.place {r : IntRegs} {addr : U64}
    (h : Initial X l past v (r.gpr.get .r12) base pages) (kept : Retains X l past v w)
    (free : Fresh l past (addr+base))
    (data : Writable X v (addr+base) val)
    (text : l.start + l.text.length ≤ (addr+base).toNat ∨ (addr+base).toNat + 8 ≤ l.start) :
    Place X r w l.sp l.n l.start l.text.length pages addr base val := by
  obtain ⟨align, low, held⟩ := kept.read h.countFree h.count
  exact ⟨⟨align, low, held⟩, h.countFree.1, h.baseFree.1, kept.read h.baseFree h.ptr,
    ⟨kept.read free data.1, kept _ val .write free data.2⟩, free.1, text⟩

#print axioms Retains.update
#print axioms Initial.external
#print axioms Initial.place

end LeanExe.X86.Loop
