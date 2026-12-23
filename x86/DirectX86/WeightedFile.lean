import DirectX86.LoopCallFile
import DirectX86.ControlStream

/-! Reuse the compiler proof for the same object with a different linked
driver. The mathematical input consists of parsed (count, value) rows. -/

set_option Elab.async false

namespace LeanExe.X86.Weighted
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot Wasm
open LeanExe.X86.LoopCall (source wasm obj fn compiled)

set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 512

def exe : Disk :=
  ⟨file_nat% "build/x86/loop-call/weighted", file_size% "build/x86/loop-call/weighted"⟩

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem files : Artifacts wasm source obj exe :=
  artifacts LoopCall.decoded linked (by decide +kernel)

abbrev Row := UInt64 × UInt64

def step (s : UInt64) (r : Row) : UInt64 := s + r.1 * r.2

def inputs (s : UInt64) (r : Row) : Words
  | 0 => r.1
  | 1 => r.2
  | _ => s

def fuel (_ : UInt64) (r : Row) : Nat := r.1.toNat + 4

theorem eval (s : UInt64) (r : Row) :
    run (fuel s r) source (source.imports.length+1) (source.initialStore : Store Unit)
      (arguments fn.numParams (inputs s r)).reverse {} =
      .Success [.i64 (step s r)] source.initialStore :=
  LoopCall.run (source.initialStore : Store Unit) {} r.1.toNat r.1 r.2 s (Nat.le_refl _)

theorem running_sum :
    Encoding.decode wasm = .ok source ∧ source.findExport "loopCall" = some 1 ∧
    Object.compileObject wasm = .ok obj.contents ∧
    Object.compileChecked wasm = .ok obj.contents ∧ Artifacts wasm source obj exe ∧
    ∃ code, locate obj exe .code = some code ∧
      RejectsLinked exe (code+185) (obj.text.size-185)
        (readWord obj.text (185+34)) (readWord obj.text (185+1)) ∧
      ∀ s xs, RunsRows source compiled exe code 1 fn
        (.descendants (Control.sites fn) (fun _ => .unlimited))
        185 inputs fuel s xs (totals step s xs) ∧
        (totals step s xs).length = xs.length ∧
        ∀ i, i < xs.length →
          (totals step s xs)[i]? = some ((xs.take (i+1)).foldl step s) := by
  obtain ⟨pos, loc, h⟩ := LoopCall.installed files
  have frame := h
  obtain ⟨off, entry, reject, _⟩ := frame
  change some 185 = some off at entry
  cases entry
  exact ⟨LoopCall.decoded, rfl, LoopCall.exact_object, LoopCall.certified, files, pos, loc,
    reject, fun s xs => ⟨h.stream (off := 185) rfl inputs fuel step eval s xs,
      totals_length step s xs, totals_prefix step s xs⟩⟩

#print axioms linked
#print axioms eval
#print axioms running_sum

end LeanExe.X86.Weighted
