module

public import DirectX86.NullState

/-! Assemble the two control paths into one induction step. An iteration
can execute either 25 or 70 body instructions. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

variable {α : Type} {X : Setting} {l : Layout} {m : Wasm.Module}
  {s : Snapshot α} {r : IntRegs} {v : MachineView}

def Nullable (m : Wasm.Module) (l : Layout) : Prop :=
  ∃ one two three rest, rest.length = 651 ∧ l.middle = nullCode one two three rest ∧
  ∀ (ps ls : List Wasm.Value) (ws : Words), ps.length = 1 → ls.length = 12 →
    ls[2]? = some (.i64 (ws 3)) → ls[8]? = some (.i64 (ws 9)) →
    ReadStep m slotFrame ps ls l.n ws one two three

def Through (X : Setting) (l : Layout) (t : Snapshot α) (r : IntRegs) (v : MachineView) :=
  fun b w => l.Here X 1190 t.ws b w ∧ preserve r b ∧ Outside X l.sp l.n v w

theorem read_path (h : Valid m l)
    (ptr : External X v (r.gpr.get .r12) (sum (loadIndex s.ws) 0) l.sp l.n s.st.mem.pages 0)
    (low : l.start + l.pre.length + 6307 < 2^47)
    (init : l.Here X 86 (tested s.ws) r v)
    (read : Reads l.n (tested s.ws) s.nullRead.ws l.middle 70
      (sum (loadIndex s.ws) 0) s.st.mem.pages 0 6201) :
    Reaches X (Through X l s.nullRead r v) 70 r v := by
  have run := read X l.start l.sp r v (l.pre ++ l.first.map UInt8.toBitVec)
    (l.last.map UInt8.toBitVec ++ l.post)
  unfold Through
  simp only [Layout.Here, Layout.text, List.map_append, List.append_assoc,
    List.length_append, List.length_map, h.first, h.body, Nat.add_assoc] at run init ⊢
  exact run init ptr (by simpa only [Nat.add_assoc] using low)

theorem skip_path (h : Valid m l) (shape : ScalarCode l)
    (clear : bit (s.ws 7) (s.ws 9) = 0) (init : l.Here X 86 (tested s.ws) r v) :
    Reaches X (Through X l s.skip r v) 25 r v := by
  obtain ⟨arm, size, middle⟩ := shape
  have pass : Interval l.n (tested s.ws) s.skip.ws l.middle 25 := by
    rw [middle]
    exact unmarked _ h.room arm size clear
  have run := pass X l.start l.sp r v (l.pre ++ l.first.map UInt8.toBitVec)
    (l.last.map UInt8.toBitVec ++ l.post)
  unfold Through
  simp only [Layout.Here, Layout.text, List.map_append, List.append_assoc,
    List.length_append, List.length_map, h.first, h.body, Nat.add_assoc] at run init ⊢
  exact (run init).mono fun _ _ res => ⟨res.1, fun g x y _ => res.2.1 g x y, res.2.2⟩

theorem body_empty (h : Valid m l) (scalar : ScalarCode l) (layout : Nullable m l)
    (room : 16 ≤ l.n) (env : Wasm.HostEnv α) (drop : Wasm.Program) (a : Snapshot α) r v :
    Body X l m env (nullBody drop) (EmptyInvariant X l a r v) 1 := by
  rintro fuel s b w enough idx lt ⟨fields, eff, regs, same⟩ init
  by_cases clear : bit (s.ws 7) (s.ws 9) = 0
  · refine .more (skip_path h scalar clear init) ?_
    rintro c u ⟨atEnd, keep, out⟩
    refine .done ⟨s.skip, idx.skip, rfl, rfl, ?_, atEnd, ?_⟩
    · exact ⟨(fields.skip.frame keep out).next lt, eff.skip.inc,
        fun g p q d => (keep g p q d).trans (regs g p q d), same.trans out⟩
    · intro rest
      exact idx.unmarked m env _ rest fuel fields.mask clear
  · obtain ⟨one, two, three, updateCode, size, middle, step⟩ := layout
    obtain ⟨safe, nil, ptr⟩ := fields.fields _ (UInt64.le_refl _) lt clear
    have run := step s.ps s.ls s.skip.ws idx.params idx.locals fields.object idx.index
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨source, read⟩ := null_read idx fields.mask clear run size room env k drop
        fields.pages safe nil
      rw [← middle] at read
      refine .more (read_path h ptr fields.low init read) ?_
      rintro c u ⟨atEnd, keep, out⟩
      refine .done ⟨s.nullRead, idx.nullRead, rfl, rfl, ?_, atEnd, source⟩
      exact ⟨(fields.nullRead.frame keep out).next lt, (eff.nullRead idx).inc,
        fun g p q d => (keep g p q d).trans (regs g p q d), same.trans out⟩

#print axioms read_path
#print axioms skip_path
#print axioms body_empty

end LeanExe.X86.Loop
