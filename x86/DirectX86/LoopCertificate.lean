module

public import DirectX86.LoopInduction

/-! A single loop slice for the body proof, without supplying any
intermediate compiler image or a relative jump target. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Link

def core (m : Wasm.Module) := (((releaseSlots m).getD []).drop 4).take 8

def slice (e : Disk) (pos top start : Nat) (pre post : List Byte) (sp : U64) (n : Nat) : Layout :=
  ⟨start, pre, e.bytes (pos+top) 86, e.bytes (pos+top+86) 1104,
    e.bytes (pos+top+1190) 82, post, sp, n⟩

theorem slice_text (e : Disk) (pos top start : Nat) (pre post : List Byte) (sp : U64) (n : Nat) :
    (slice e pos top start pre post sp n).text =
      pre ++ ((e.bytes (pos+top) 1272).map UInt8.toBitVec ++ post) := by
  rw [e.split (pos+top) 1190 82, e.split (pos+top) 86 1104]
  simp only [slice, Layout.text]

/-- An already exhausted loop does not need any hypothesis about its body. -/
def Exhausted (m : Wasm.Module) (l : Layout) : Prop :=
  ∀ {α : Type} (env : Wasm.HostEnv α) (p : Wasm.Program)
    (X : Setting) (s : Snapshot α) r v fuel, Indexed s → s.ws 6 ≤ s.ws 9 →
    l.Here X 0 s.ws r v →
    Wasm.execOne (fuel+2) m s.st s.frame (stmt p) env = .Break 0 s.st s.frame ∧
    Reaches X (fun b w => l.Here X 1272 (tested s.ws) b w ∧
      Keeps r b ∧ Outside X l.sp l.n v w) 14 r v

theorem Valid.stop {m : Wasm.Module} {l : Layout} (h : Valid m l) : Exhausted m l := by
  intro α env p X s r v fuel idx full init
  have no : ¬ s.ws 9 < s.ws 6 := Nat.not_lt.mpr full
  have first := idx.head m env p fuel
  rw [ite_eq_right no] at first
  refine ⟨leave first, ?_⟩
  have next := h.entry.2.2.2.2 l.n s.ws h.room X l.start l.sp r v l.pre
    (l.middle.map UInt8.toBitVec ++ (l.last.map UInt8.toBitVec ++ l.post))
    (by simp only [List.length_append, List.length_map, h.body, h.last]; omega)
  have nz : ge (s.ws 9) (s.ws 6) ≠ 0 := by rw [ge, ite_eq_left full]; decide
  simp only [Layout.Here, Layout.text, List.map_append, List.append_assoc, Nat.add_zero] at init ⊢
  simp only [nz, ↓reduceIte] at next
  exact next init

def Certificate (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  RecordLoop src m o e start next ∧ releaseSlots m = some (iteration (core m)) ∧
    ∃ pos, locate o e .code = some pos ∧
    ∀ (base : Nat) (pre post : List Byte) (sp : U64) (n : Nat),
      let l := slice e pos (next-1190) base pre post sp n
      15 ≤ n → Valid m l ∧ Exhausted m l ∧
      ∀ {α : Type} (env : Wasm.HostEnv α) X I minFuel,
        Stable X l I → Body X l m env (core m) I minFuel → Complete X l m env (core m) I minFuel

theorem certify {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (h : RecordLoop src m o e start next) (seg : ChildSegment src m o e start)
    (part : releaseSlots m = some (iteration (core m))) :
    Certificate src m o e start next := by
  refine ⟨h, part, ?_⟩
  obtain ⟨_, _, _, pos, _, _, _, loc, _, _, _, gap, _, _, _, entry, ending⟩ := h
  obtain ⟨_, _, _, shape, _⟩ := seg.1.2
  refine ⟨pos, loc, ?_⟩
  intro base pre post sp n l room
  have valid : Valid m l := by
    refine ⟨by simp [l, slice, Disk.bytes], by simp [l, slice, Disk.bytes],
      by simp [l, slice, Disk.bytes], room, entry, ?_⟩
    intro ps ls ws params locals idx
    let f : Native.Frame := ⟨0,0,0,0,0,0,List.replicate 13 .i64,[]⟩
    refine ⟨f, ?_⟩
    change BackEdge m f (e.bytes (pos+(next-1190)+1190) 82) ps ls n ws
    rw [Nat.add_assoc, gap]
    exact ending f ps ls n ws shape params locals room idx
  exact ⟨valid, valid.stop, fun _ _ _ _ => iterations valid⟩

#print axioms slice_text
#print axioms Valid.stop
#print axioms certify

end LeanExe.X86.Loop
