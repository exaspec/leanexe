module

public import LeanExe.Optimization.Alias

@[expose] public section

/-! Infer a bounded write effect for a checked array increment with
a constant modulus. Neither the value of the array header nor the
provenance of the two pointers is an assumption of the summary. -/

namespace LeanExe.Optimization.Alias

open Wasm ArrayRange

def Summary (m : Module) (id : Nat) (n : UInt64) : Prop :=
  ∀ (f : Nat) {σ : Type} (st : Store σ) env x d arg vs t out,
    Separate n x d →
    run f m id st (arg :: .i64 d :: vs) env = .Success out t →
    (∃ rest, out = .i64 d :: rest) ∧ st.mem.pages = t.mem.pages ∧
      length st.mem x = length t.mem x

@[match_pattern] def increment (n : UInt64) : Program :=
  [.constI64 n, .localSet 4, .localGet 1, .localSet 3,
   .block 0 1 [.localGet 3, .localGet 4, .remUI64] [] [.i64],
   .localTee 2, .localSet 3, .localGet 2, .localTee 4, .localGet 0, .wrapI64,
   .load64 0, .ltUI64, .extendUI32, .localSet 5, .localGet 4, .localSet 4,
   .localGet 5, .wrapI64,
   .iff 0 1 [.localGet 0, .localGet 4, .constI64 1, .addI64, .constI64 3, .shlI64,
     .addI64, .wrapI64, .load64 0] [.constI64 0] [] [.i64],
   .constI64 1, .addI64, .localSet 4, .localGet 0, .localSet 5,
   .localGet 3, .localGet 5, .wrapI64, .load64 0, .ltUI64,
   .iff 0 0 [.localGet 3, .localSet 6, .localGet 5, .localGet 6, .constI64 1, .addI64,
     .constI64 3, .shlI64, .addI64, .wrapI64, .localGet 4, .store64 0] [],
   .localGet 5]

@[match_pattern] def bucket (n : UInt64) (ls : List ValueType) (tid : Option Nat) : Wasm.Function :=
  ⟨[.i64,.i64], .i64 :: .i64 :: .i64 :: .i64 :: .i64 :: ls, increment n, [.i64], tid⟩

set_option maxHeartbeats 2500000 in
theorem bucket_summary {m : Module} {id : Nat} {n : UInt64} {ls : List ValueType}
    {tid : Option Nat} (dom : m.imports[id]? = none)
    (fn : m.funcs[id - m.imports.length]? = some (bucket n ls tid))
    (pos : n ≠ 0) (fits : 8 * (n.toNat + 1) < 2^32) : Summary m id n := by
  intro f σ st env x d arg vs t out sep ok
  have h4 : 4 < 2 + (ls.length + 1 + 1 + 1 + 1 + 1) := by omega
  have h3 : 3 < 2 + (ls.length + 1 + 1 + 1 + 1 + 1) := by omega
  have h2 : 2 < 2 + (ls.length + 1 + 1 + 1 + 1 + 1) := by omega
  have h5 : 5 < 2 + (ls.length + 1 + 1 + 1 + 1 + 1) := by omega
  have h6 : 6 < 2 + (ls.length + 1 + 1 + 1 + 1 + 1) := by omega
  obtain _ | _ | k := f
  all_goals simp only [run_eq dom, fn, bucket, increment, Wasm.Function.numParams,
      Wasm.Function.toLocals, exec, execOne.eq_def] at ok
  all_goals simp (config := { decide := true }) [ValueType.zero, h3,h4] at ok
  all_goals cases arg <;> simp (config := { decide := true }) [pos,h2,h3,h4] at ok
  rename_i a
  have lt : a % n < n := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod]
    apply Nat.mod_lt
    have : n.toNat ≠ 0 := fun e => pos (UInt64.toNat_inj.mp e)
    omega
  have frame := apart fits sep lt
  by_cases oob : st.mem.pages * 65536 < d.toNat % 4294967296 + 8
  · simp only [ite_eq_left oob] at ok
    contradiction
  by_cases inRange : a % n < st.mem.read64 (UInt32.ofNat (d.toNat % 4294967296)) <;>
    simp (config := { decide := true }) [oob, inRange, h3,h4,h5, exec, execOne.eq_def] at ok
  · by_cases bad : st.mem.pages * 65536 <
        (d.toNat + ((a.toNat % n.toNat + 1) % 18446744073709551616) <<< 3) % 4294967296 + 8
    · simp only [ite_eq_left bad] at ok
      contradiction
    simp (config := { decide := true }) [bad, oob, inRange, h3,h4,h5,h6,exec,execOne.eq_def] at ok
    rcases ok with ⟨rfl,rfl⟩
    refine ⟨⟨_,rfl⟩, rfl, ?_⟩
    simp [wordAt, address] at frame
    unfold length
    rw [UInt32.add_zero]
    exact (unchanged _ _ _ _ frame).symm
  · rcases ok with ⟨rfl,rfl⟩
    exact ⟨⟨_,rfl⟩,rfl,rfl⟩

/-- Match the decoded callee, including the control and result types. -/
def infer (m : Module) (id : Nat) : Option {n : UInt64 // Summary m id n} :=
  if dom : m.imports[id]? = none then
    match h : m.funcs[id - m.imports.length]? with
    | some (bucket n ls tid) =>
      if hn : n ≠ 0 ∧ 8 * (n.toNat + 1) < 2^32 then
        some ⟨n, bucket_summary (ls := ls) (tid := tid) dom h hn.1 hn.2⟩
      else none
    | _ => none
  else none

end LeanExe.Optimization.Alias
