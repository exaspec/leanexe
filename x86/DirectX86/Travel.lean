module

public import DirectX86.SlotMatch
public import DirectX86.ControlEdges

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

def Travel (im : Image) (n p q : Nat) (ws us : Words) (steps : Nat) : Prop :=
  ∀ {X : Setting} {base : Nat} {sp : U64} {r : IntRegs} {w : MachineView},
    At X base (text im) sp n ws p r w →
    Reaches X (fun s u => At X base (text im) sp n us q s u ∧
      Keeps r s ∧ s.flags.df = r.flags.df ∧ Outside X sp n w u) steps r w

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {src dst k steps next : Nat} {ws us vs : Words}

theorem Travel.same : Travel im n p p ws ws 0 :=
  fun start => show _ ∧ _ ∧ _ ∧ _ from ⟨start, fun _ _ _ => rfl, rfl, .refl⟩

theorem Travel.thenDo (one : Travel im n p q ws us steps) (two : Travel im n q k us vs next) :
    Travel im n p k ws vs (steps + next) := by
  intro X base sp r w here
  rw [Nat.add_comm]
  refine (one here).bind ?_
  rintro b z ⟨mid,first,df,frame⟩
  refine (two mid).mono ?_
  rintro d u ⟨final,second,endDF,rest⟩
  exact ⟨final, first.trans second, endDF.trans df, frame.trans rest⟩

theorem Relative.bound (h : Relative z im p xs l) (atLabel : z.labels[l]? = some (some q)) :
    q < (text im).length := by
  obtain ⟨pre,chunk,post,_,eq,len,_,ne,_⟩ := (h.toTarget atLabel).2
  change text im = _ at eq
  have pos := List.length_pos_iff.mpr ne
  rw [eq, List.length_append, List.length_append, len]
  omega

theorem Relative.travel (h : Relative z im p [0xe9] l)
    (atLabel : z.labels[l]? = some (some q)) : Travel im n p q ws ws 1 := by
  intro X base sp r w here
  have enc := h.jump atLabel base
  obtain ⟨rip,rsp,cells⟩ := here
  have low : (pc base q).toNat < 2^47 := by
    have bound := h.bound atLabel
    have fits := cells.low
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step cells.text cells.low enc rip fun _ _ _ _ _ => ?_
  apply Slot.jumpTo <;> dsimp only <;> rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · exact low
  · rw [Reaches]
    exact ⟨⟨rfl,rsp,cells⟩,fun _ _ _ => rfl,rfl,.refl⟩

theorem Seen.jump (h : Seen v (Native.jump l) a () b) (atLabel : v.labels.labels[l]? = some (some q)) :
    Travel v.image n a.code.size q ws ws 1 := by
  unfold Native.jump at h
  exact h.rel.1.travel atLabel

theorem Seen.copy (h : Seen v (Native.loadA src) a () b) (j : Seen v (Native.saveA dst) b () c)
    (room : v.slots ≤ n) :
    Travel v.image n a.code.size c.code.size ws (put ws dst (ws src)) 2 := by
  obtain ⟨lt,read,mid⟩ := h.loadA
  obtain ⟨fit,write,after⟩ := j.saveA
  rw [mid] at write after
  rw [after]
  intro X base sp r w here
  exact fillDF (arg := .localWord src) here (Nat.lt_of_lt_of_le lt room)
    (Nat.lt_of_lt_of_le fit room) (Bool.and_eq_true_iff.mpr ⟨read,write⟩)

#print axioms Relative.travel
#print axioms Seen.copy

end LeanExe.X86.Native.Interval
