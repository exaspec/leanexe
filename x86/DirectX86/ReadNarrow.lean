module

public import DirectX86.ResultWords
public import DirectX86.Wrap

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

open Execution Typed Wasm

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {ty : ValueType} {u : Value} {x : U64} {ws : Words} {d : Builder}

def cleanWord (ty : ValueType) (x : U64) : U64 :=
  if ty == .i32 || ty == .f32 then (x.setWidth 32).setWidth 64 else x

theorem clean_value (ok : hasType u ty) (rep : Represents x u) :
    cleanWord ty x = (bits u).toBitVec := by
  cases u <;> cases ty <;> try contradiction
  all_goals simp only [cleanWord,Represents,bits] at rep ⊢
  all_goals rw [rep]; rfl

theorem Seen.narrowed (h : Seen v (Native.narrow ty) a () b)
    {X : Setting} {r : IntRegs} {w : MachineView} {base : Nat}
    (rip : r.rip = pc base a.code.size)
    (low : base + (text v.image).length < 2^47)
    (code : PointsTo w.kernel.space X.footprint w.mem .execute base (text v.image))
    (ok : hasType u ty) (rep : Represents (r.gpr.get .rax) u) :
    Reaches X (fun s t => s.rip = pc base b.code.size ∧
      s.gpr.get .rax = (bits u).toBitVec ∧ Keeps r s ∧
      s.flags.df = r.flags.df ∧ t = w)
      (if ty == .i32 || ty == .f32 then 1 else 0) r w := by
  have eq := clean_value ok rep
  unfold Native.narrow at h
  unfold cleanWord at eq
  split at h
  next isShort =>
    rw [ite_eq_left isShort] at eq ⊢
    obtain ⟨bytes,after⟩ := h.raw
    have enc := bytes.matches (op := truncateA) (by decide +kernel)
    refine Slot.step code low enc rip fun _ _ _ _ _ => Slot.truncate ?_
    rw [Reaches,after]
    refine ⟨rfl,?_,?_,rfl,rfl⟩
    · simpa only [IntRegs.set,Table.get_set_self] using eq
    · intro g ne _
      simp [IntRegs.set,Table.get_set,ne]
  next wide =>
    rw [ite_eq_right wide] at eq ⊢
    obtain ⟨_,rfl⟩ := h.pure
    rw [Reaches]
    exact ⟨rip,eq,fun _ _ _ => rfl,rfl,rfl⟩

theorem Seen.clean (read : Seen v (Native.loadA i) a () b)
    (mid : Seen v (Native.narrow ty) b () c) (store : Seen v (Native.saveA l) c () d)
    (room : v.slots ≤ n) (ok : hasType u ty) (rep : Represents (ws i).toBitVec u) :
    Travel v.image n a.code.size d.code.size ws (put ws l (bits u))
      ((1+(if ty == .i32 || ty == .f32 then 1 else 0))+1) := by
  intro X base sp r w here
  obtain ⟨rip,rsp,cells⟩ := here
  obtain ⟨il,load,atB⟩ := read.loadA
  obtain ⟨jl,save,atD⟩ := store.saveA
  have il := Nat.lt_of_lt_of_le il room
  have jl := Nat.lt_of_lt_of_le jl room
  obtain ⟨ai,lo⟩ := cells.limits il
  obtain ⟨aj,hi⟩ := cells.limits jl
  refine Slot.step cells.text cells.low load rip fun _ _ _ plain restart =>
    loadWord (value := (ws i).toBitVec) plain restart (by rw [rsp]; rfl)
      ai lo (cells.data i il _ (.inl rfl)) ?_
  refine (mid.narrowed (r := {r.set .rax (ws i).toBitVec with rip := pc base (a.code.size+8)})
    (by rw [atB]) cells.low cells.text ok (by simpa only [IntRegs.set,Table.get_set_self] using rep)).bind (k := 1) ?_
  rintro s u₀ ⟨next,rax,same,df,rfl⟩
  have keep : Keeps r s :=
    fun g ne nc => (same g ne nc).trans (by simp [IntRegs.set,Table.get_set,ne])
  have sp' := (keep .rsp (by decide) (by decide)).trans rsp
  refine Slot.step cells.text cells.low save next fun _ _ _ plain restart =>
    storeWord (value := (ws l).toBitVec) plain restart (by rw [sp']; rfl)
      aj hi (cells.data l jl _ (.inr rfl)) ?_
  rw [Reaches,atD]
  refine ⟨⟨rfl,sp',?_⟩,keep,df,?_⟩
  · simpa only [rax,updated] using cells.update jl (bits u)
  · simpa only [rax,updated] using cells.outside jl (bits u)

#print axioms Seen.clean

end LeanExe.X86.Native.Interval
