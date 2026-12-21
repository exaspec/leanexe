import DirectX86.StateRun
import DirectX86.StateValidity
import DirectX86.StateReentry
import DirectX86.InfoResult

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

namespace LeanExe.X86.StateModule
open Link Execution Native Wasm.SmallStep

open Object.Info _root_.X86.Demo

private theorem cost {i n : Nat} (defined : 3 ≤ i)
    (value : readWord obj.text (image_entries[i]?.getD 0 + 1) = n) :
    charge sample installed i = n := by
  have ok : sample.imports.length ≤ i := defined
  rw [charge, ite_eq_right (Nat.not_lt_of_ge ok), installed, files.linkedImage_eq image_entries_eq]
  dsimp only
  exact value

structure Charges : Prop where
  mixed : charge sample installed 4 = 80
  caller : charge sample installed 5 = 64
  read : charge sample installed 7 = 48
  host : charge sample installed 16 = 48
  afterHost : charge sample installed 17 = 48
  fail : charge sample installed 19 = 32

theorem charges : Charges := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply cost (by decide)
    rw [Disk.text_word]
    decide +kernel

theorem compiled :
    ∃ c data, locate obj exe .info = some data ∧
      Object.Info.read.run (exe.bytes data (obj.length 2)) = .ok (c, []) ∧
      Program sample installed c := by
  obtain ⟨_, data, c, _, found, _, parsed, proved⟩ :=
    Object.Info.linked files (by decide +kernel) state.validity exact_object
  exact ⟨c, data, found, parsed, proved⟩

noncomputable def descriptor := compiled.choose

theorem program : Program sample installed descriptor :=
  compiled.choose_spec.choose_spec.2.2

theorem parsed : ∃ data, locate obj exe .info = some data ∧
    Object.Info.read.run (exe.bytes data (obj.length 2)) = .ok (descriptor, []) := by
  obtain ⟨data, found, result, _⟩ := compiled.choose_spec
  exact ⟨data, found, result⟩

variable {X : Setting} {s : Site} {x : Machine}

def Invocation (X : Setting) (s : Site) (x : Machine) (name : String) (i : Nat)
    (calls : Request Unit → Machine → (Machine → Prop) → Prop)
    (xs : List (Request Unit)) (status : UInt32) (values : List Wasm.Value) :=
  functionIndex descriptor.exports name.toUTF8.data.toList = some i ∧
  ∃ f, descriptor.functions[i]? = some f ∧ installed.entries[i]? = some f.entry ∧
    let y := descriptor.enter s f x
    Runs X calls (Returned sample installed X s host y fresh status values) xs y

abbrev callbacks (X : Setting) (s : Site) (n : Nat) :=
  callbackAt sample installed X s host n

theorem invoke {name : String} {i n : Nat} {ty : Wasm.FuncType}
    {args vs : List Wasm.Value} {xs : List (Request Unit)}
    (exported : sample.findExport name = some i) (sig : Execution.signature sample i = some ty)
    (call : Caller sample installed X s host () args x)
    (types : typed args ty.params) (space : max ty.params.length ty.results.length ≤ s.count)
    (done : Completes sample installed host i fresh args n xs fresh (.done vs.reverse))
    (enough : n ≤ s.budget.toNat) (room : n ≤ s.stackBytes) :
    Invocation X s x name i (callbacks X s n) xs 0 vs := by
  obtain ⟨found, f, atF, entry, run⟩ := program.completed exported sig
    stateless.resolved stable (stateless.responsive stable) call types space done enough room
  rw [matchesResult, List.reverse_reverse] at run
  exact ⟨found, f, atF, entry, run⟩

theorem mixed (v : UInt32) (call : Caller sample installed X s host () [.i32 v] x)
    (space : 4 ≤ s.count) (enough : 144 ≤ s.budget.toNat) (room : 144 ≤ s.stackBytes) :
    Invocation X s x "prefix" 5 (callbacks X s 144) [] 0 (prefixValues v) := by
  refine invoke (ty := ⟨[.i32], [.i64, .i64, .i32, .f64]⟩) rfl rfl call
    ⟨trivial, trivial⟩ space (replayCall.sound (prefix_call fresh v) ?_) enough room
  have noInline : specialized sample 5 = false := by decide +kernel
  simp [mixedCalls, Execution.peak, live, nested, allocate, noInline, charges.mixed, charges.caller]

theorem overlap (call : Caller sample installed X s host () [.i32 3] x)
    (space : 1 ≤ s.count) (enough : 48 ≤ s.budget.toNat) (room : 48 ≤ s.stackBytes) :
    Invocation X s x "read" 7 (callbacks X s 48) [] 0 [.i64 0x032a01] :=
  invoke (ty := ⟨[.i32], [.i64]⟩) rfl rfl call ⟨trivial, trivial⟩ space
    (read_overlap charges.read) enough room

theorem bits (call : Caller sample installed X s host () [.i32 0xffffffff] x)
    (space : 2 ≤ s.count) :
    Invocation X s x "bits" 2 (callbacks X s 0) [⟨2, fresh, [.i32 0xffffffff]⟩]
      0 [.i32 0x00112233, .f32 0x3f800000] :=
  invoke (ty := ⟨[.i32], [.i32, .f32]⟩) rfl rfl call ⟨trivial, trivial⟩ space
    (replayCall.sound (exported_import fresh) (Nat.le_refl _)) (Nat.zero_le _) (Nat.zero_le _)

theorem failed (call : Caller sample installed X s host () [] x)
    (enough : 32 ≤ s.budget.toNat) (room : 32 ≤ s.stackBytes) :
    Invocation X s x "fail" 19 (callbacks X s 32) [⟨1, fresh, []⟩] 33 [] := by
  have bound : Execution.peak sample installed [allocate sample installed 19] [] ≤ 32 := by
    simp [Execution.peak, allocate, charges.fail]
  obtain ⟨found, f, atF, entry, run⟩ := program.completed (i := 19) (name := "fail")
    (ty := ⟨[], []⟩) rfl rfl stateless.resolved stable (stateless.responsive stable) call
    trivial (Nat.zero_le _) (replayCall.sound (failed_import fresh) bound) enough room
  refine ⟨found, f, atF, entry, run.mono ?_⟩
  rintro z ⟨code, reported, ret⟩
  change some (33 : UInt32) = some code at reported
  cases reported
  exact ret

theorem reentry (call : Caller sample installed X s host () [.i64 maxWord] x)
    (back : _root_.X86.User.U64) (ret : back.toNat < 2^47)
    (space : 1 ≤ s.count) (enough : 96 ≤ s.budget.toNat)
    (pad : Nat) (room : 128 + 16*pad ≤ s.stackBytes) :
    functionIndex descriptor.exports "afterHost".toUTF8.data.toList = some 17 ∧
    ∃ f, descriptor.functions[17]? = some f ∧ installed.entries[17]? = some f.entry ∧
      Invocation X s x "host" 16 (reentrant installed X s f.entry pad back)
        [request fresh maxWord] 0 [.i64 maxWord] := by
  obtain ⟨found, f, atF, ident⟩ := program.desc.find program.valid
    (name := "afterHost") (idx := 17) rfl
  refine ⟨found, f, atF, ident.1, ?_⟩
  have bound : Execution.peak sample installed [allocate sample installed 16] [] ≤ 48 := by
    simp [Execution.peak, allocate, charges.host]
  have go : Invocation X s x "host" 16 (callbacks X s 48)
      [request fresh maxWord] 0 [.i64 maxWord] :=
    invoke (ty := ⟨[.i64], [.i64]⟩) rfl rfl call ⟨trivial, trivial⟩ space
      (replayCall.sound (host_call fresh maxWord) bound) (by omega) (by omega)
  obtain ⟨outer, fn, row, atPC, run⟩ := go
  exact ⟨outer, fn, row, atPC, run.one fun _ _ cb =>
    dispatch program.body ident.1 charges.afterHost enough room ret cb⟩

#print axioms charges
#print axioms program
#print axioms parsed
#print axioms mixed
#print axioms overlap
#print axioms bits
#print axioms failed
#print axioms reentry

end LeanExe.X86.StateModule
