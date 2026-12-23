module

public import DirectX86.GuardCompile

/-! The first four instructions of the record slot loop. The loop body
begins 86 bytes from its header. Its exit is 1186 bytes further. -/

@[expose] public section

namespace LeanExe.X86.Loop
open LeanExe.X86.Native LeanExe.X86.Slot

def inputs := pushLocal 9 13 ++ pushLocal 6 14
def dispatch := cmpBytes 13 ++ jumpBytes 13 5 1186
def headBytes := inputs ++ dispatch

def first (b : Builder) := Slot.extend b (pushLocal 9 13) 14
def second (b : Builder) := Slot.extend (first b) (pushLocal 6 14) 15
def comparedCode (b : Builder) := Slot.extend (second b) (cmpBytes 13) 15

theorem lower (m : Wasm.Module) (f : Frame) (depth : Nat) (targets : List Target)
    (top exit : Label) (b : Builder) (layout : f.locals = List.replicate 13 .i64) :
    (Native.sequence m f (depth+1) (⟨top,0,[]⟩ :: ⟨exit,0,[]⟩ :: targets) [] header).run b =
      .ok (some [], guarded (comparedCode b) 13 exit) := by
  have idx : (plain m f 0 [] (.localGet 9)).run b = .ok ([.i64], first b) :=
    emit_local m f 0 [] b (i := 9) (dst := 13) (by rw [layout]; rfl) (by rw [layout]; rfl) (by decide)
  have width : (plain m f 0 [.i64] (.localGet 6)).run (first b) = .ok ([.i64,.i64], second b) :=
    emit_local m f 0 [.i64] (first b) (i := 6) (dst := 14)
      (by rw [layout]; rfl) (by rw [layout]; rfl) (by decide)
  have cmp : (plain m f 0 [.i64,.i64] .geUI64).run (second b) = .ok ([.i32], comparedCode b) :=
    emit_ge m f 0 [] (second b) (i := 13) (by decide) (by rw [layout]; rfl) (by decide)
  rw [guard_sequence, StateT.run_bind, idx]
  simp only [StateT.run_bind]
  simp only [bind, Except.bind, width, cmp]
  exact test_code (i := 13) f (comparedCode b) exit (by rw [layout]; rfl) (by decide)

theorem patch :
    Native.put32 (Native.put32 (inputs ++ cmpBytes 13 ++ jumpBytes 13 0 0).toByteArray 77 5)
      82 1186 = headBytes.toByteArray := by
  unfold Native.put32
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

def args (ws : Words) := put (put ws 13 (ws 9)) 14 (ws 6)

theorem getBoth (ws : Words) {n : Nat} (room : 15 ≤ n) :
    Interval n ws (args ws) inputs 4 := by
  have a : Interval n ws (put ws 13 (ws 9)) (pushLocal 9 13) 2 :=
    Interval.fill (arg := .localWord 9) (show 9 < n by omega) (by omega) (by decide +kernel) rfl
  have b : Interval n (put ws 13 (ws 9)) (args ws) (pushLocal 6 14) 2 :=
    Interval.fill (arg := .localWord 6) (show 6 < n by omega) (by omega) (by decide +kernel) rfl
  exact a.append b

theorem header_source {α : Type} (m : Wasm.Module) (fuel : Nat) (st : Wasm.Store α)
    (env : Wasm.HostEnv α) (s : Wasm.Locals) (ws : Words) (rest : Wasm.Program)
    (idx : s.get 9 = some (.i64 (ws 9))) (bound : s.get 6 = some (.i64 (ws 6))) :
    Wasm.exec (fuel+1) m st s (header ++ rest) env =
      if ge (ws 9) (ws 6) = 0 then Wasm.exec (fuel+1) m st s rest env else .Break 1 st s := by
  have other : ({s with values := .i64 (ws 9) :: s.values} : Wasm.Locals).get 6 =
      some (.i64 (ws 6)) := bound
  simp only [header, List.cons_append, List.nil_append]
  rw [Wasm.exec, Wasm.execOne.eq_def]
  simp only [idx]
  rw [Wasm.exec, Wasm.execOne.eq_def]
  simp only [other]
  exact condition m fuel st env s _ _ rest

#print axioms lower
#print axioms patch
#print axioms getBoth
#print axioms header_source

end LeanExe.X86.Loop
