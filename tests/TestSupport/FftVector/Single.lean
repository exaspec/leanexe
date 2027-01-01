module

public import TestSupport.FftVector.SingleRun
public import Library.Numerics.Fourier.Fft.RoundRadius
public import LeanExe.Encoding.Correctness
public import LeanExe.Encoding.RoundTrip

@[expose] public section

/-! Exact readout, reuse of a single plan, and round trips through the two exports. -/

namespace FftVector.Single

open Wasm Library.Numerics.Fourier.Fft LeanExe.ProofKit.Memory
open LeanExe.ProofKit.F64Bits

def atIndex (A : Plan) (s : Store α) (i : Nat) : C :=
  let half := 2 ^ A.m
  let p := A.data (i % half)
  let lane := if i < half then 0 else 8
  (Float.ofBits (s.mem.read64 (p + lane)), Float.ofBits (s.mem.read64 (p + 16 + lane)))

def restore (A : Plan) (s : Store α) : Array Float :=
  Array.ofFn fun j : Fin (2 * 2 ^ (A.m + 1)) =>
    let z := atIndex A s (j.val / 2)
    if j.val % 2 = 0 then z.1 else z.2

variable {α : Type} {m : Module} {A : Plan} {s last : Store α} {x z : Array Float} {back : Bool}

theorem Output.read (o : Output A s z) {i : Nat} (hi : i < 2 ^ (A.m + 1)) :
    atIndex A s i = sample z i := by
  have rem := Nat.mod_lt i (by positivity : 0 < 2 ^ A.m)
  have h := o (i % 2 ^ A.m) rem
  obtain ⟨ar, br⟩ := unpack h.real
  obtain ⟨ai, bi⟩ := unpack h.imag
  by_cases small : i < 2 ^ A.m
  · simp only [atIndex, ite_eq_left small, UInt32.add_zero, ar, ai, ofBits_toBits, Prod.mk.eta]
    rw [Nat.mod_eq_of_lt small]
  · have eq : i % 2 ^ A.m + 2 ^ A.m = i := by
      rw [pow_succ] at hi
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [atIndex, ite_eq_right small, br, bi, ofBits_toBits, Prod.mk.eta, eq]

theorem Output.restore_eq (o : Output A s z) (sz : z.size = 2 * 2 ^ (A.m + 1)) :
    restore A s = z := by
  unfold restore
  apply Array.ext
  · rw [Array.size_ofFn, sz]
  intro j _ hj
  rw [Array.getElem_ofFn, ← getElem!_pos z j hj]
  rw [sz] at hj
  simp only [o.read (i := j / 2) (by omega), sample]
  split
  · rw [show 2 * (j / 2) = j by omega]
  · rw [show 2 * (j / 2) + 1 = j by omega]

theorem Fits.size (h : Fits A x) (back : Bool) : (result back x).size = 2 * 2 ^ (A.m + 1) := by
  have hm := A.small
  cases back
  · exact fftWith_size _ _ _ _ h.1 (by omega) h.2
  · exact (ifft_get x _ h.1 (by omega) h.2).1

def Executes (m : Module) : Prop :=
  ∀ {α : Type} (env : HostEnv α) {A : Plan} {s : Store α} {x : Array Float} (back : Bool),
    FitsPlan A → Fits A x → Loaded A s x →
    Runs false env m (runId back) s A.args.reverse (fun last vs =>
      Result A back x s last vs ∧ restore A last = result back x)

structure Request where
  back : Bool
  input : Array Float

def Repeated (m : Module) (env : HostEnv α) (A : Plan) : List Request → Store α → Prop
  | [], s => Installed A s
  | r :: more, s =>
    let first := load A r.input s
    Frame A.toLayout s first ∧ Loaded A first r.input ∧
      Runs false env m (runId r.back) first A.args.reverse (fun last vs =>
        Result A r.back r.input first last vs ∧ restore A last = result r.back r.input ∧
          Frame A.toLayout s last ∧ Repeated m env A more last)

theorem Executes.all (run : Executes m) (env : HostEnv α) (h : FitsPlan A)
    (rs : List Request) (fit : ∀ r ∈ rs, Fits A r.input) (setup : Installed A s) :
    Repeated m env A rs s := by
  induction rs generalizing s with
  | nil => exact setup
  | cons r rs ih =>
    obtain ⟨frame, input⟩ := load_ready h setup r.input
    refine ⟨frame, input, (run env r.back h (fit r (by simp)) input).mono ?_⟩
    rintro last vs ⟨out, eq⟩
    exact ⟨out, eq, frame.trans out.1, ih (fun t ht => fit t (List.mem_cons_of_mem r ht)) out.2.1⟩

set_option exponentiation.threshold 4096

def Small (A : Plan) (x : Array Float) : Prop :=
  x.size = 2 * 2 ^ (A.m + 1) ∧ (∀ v ∈ x, CodeLib.IEEE64.Finite v.toBits) ∧
    (∑ j ∈ Finset.range (2 ^ (A.m + 1)), ‖sig x j‖) ≤ 2 ^ 970

def Recovered (A : Plan) (x z : Array Float) : Prop :=
  z = ifft (fft x) ∧ z.size = x.size ∧ ∀ k < 2 ^ (A.m + 1), ApproxAt z k (sig x k)
    ((72 * (A.m + 1 : Nat) + 4) / 2 ^ 53 * (∑ j ∈ Finset.range (2 ^ (A.m + 1)), ‖sig x j‖) +
      2 ^ (A.m + 1) / 2 ^ 1070)

def RoundTrip (m : Module) (env : HostEnv α) (A : Plan) (s : Store α) (x : Array Float) : Prop :=
  Runs false env m 5 s A.args.reverse (fun mid vs =>
    Result A false x s mid vs ∧ restore A mid = fft x ∧
      let next := load A (restore A mid) mid
      Frame A.toLayout mid next ∧ Loaded A next (fft x) ∧
        Runs false env m 6 next A.args.reverse (fun last vals =>
          Result A true (fft x) next last vals ∧ Frame A.toLayout s last ∧
            Recovered A x (restore A last)))

theorem Executes.round (run : Executes m) (env : HostEnv α) (h : FitsPlan A)
    (fx : Fits A x) (bx : Fits A (fft x)) (input : Loaded A s x) :
    RoundTrip m env A s x := by
  apply (run env false h fx input).mono
  rintro mid vs ⟨fw, eq⟩
  change restore A mid = fft x at eq
  refine ⟨fw, eq, ?_⟩
  rw [eq]
  obtain ⟨frame, next⟩ := load_ready h fw.2.1 (fft x)
  refine ⟨frame, next, (run env true h bx next).mono ?_⟩
  rintro last vals ⟨inv, recovered⟩
  refine ⟨inv, (fw.1.trans frame).trans inv.1, recovered, ?_⟩
  rw [recovered]
  exact ⟨(bx.size true).trans fx.1.symm,
    roundtrip_radius x _ fx.1 (by have := A.small; omega) fx.2 bx.2⟩

def VerifiedFile (file : ByteArray) : Prop :=
  Encoding.ValidBinary file ∧ ∃ m, Encoding.decode file = .ok m ∧ Encoding.Spec.Validity.Module m ∧
    m.exports = [{name := "fft", funcIdx := 5}, {name := "ifft", funcIdx := 6}] ∧
    m.memoryExports = [("memory", 0)] ∧ m.imports = [] ∧ m.startFunc = none ∧
    m.memory = some {pagesMin := 1} ∧ m.extraMemories = [] ∧ Executes m ∧
    (∀ {α : Type} (env : HostEnv α) (A : Plan) (rs : List Request) (s : Store α),
      FitsPlan A → bytes A ≤ s.mem.pages * 65536 → (∀ r ∈ rs, Fits A r.input) →
      WritesRange s (install A s) A.phase (bytes A) ∧ Repeated m env A rs (install A s)) ∧
    (∀ {α : Type} (env : HostEnv α) (A : Plan) (s : Store α) (x : Array Float),
      FitsPlan A → Fits A x → Fits A (fft x) → Loaded A s x → RoundTrip m env A s x) ∧
    (∀ {α : Type} (env : HostEnv α) (A : Plan) (s : Store α) (x : Array Float),
      FitsPlan A → Small A x → Loaded A s x → RoundTrip m env A s x)

theorem verify {step : Wasm.Function} {file : ByteArray} (code : HasStages (program step))
    (encoded : Encoding.encode (program step) = .ok file)
    (locals : ∀ f ∈ (program step).funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (valid : Encoding.Spec.Validity.Module (program step)) : VerifiedFile file := by
  have run : Executes (program step) := by
    intro α env A s x back h fit input
    exact (execute code h fit input env back).mono fun _ _ out =>
      ⟨out, out.2.2.1.restore_eq (fit.size back)⟩
  refine ⟨Encoding.encode_valid _ _ valid encoded, program step, Encoding.decode_encode _ _ locals encoded,
    valid, rfl, rfl, rfl, rfl, rfl, rfl, run, ?_, fun env _ _ _ => run.round env, ?_⟩
  · intro α env A rs s h room fits
    obtain ⟨writes, ready⟩ := installed h room
    exact ⟨writes, run.all env h rs fits ready⟩
  · intro α env A s x h small input
    obtain ⟨sz, fin, mass⟩ := small
    obtain ⟨ok, inv⟩ := roundtrip_ready x _ sz (by have := A.small; omega) fin mass
    have fx : Fits A x := ⟨sz, ok⟩
    exact run.round env h fx ⟨fx.size false, inv⟩ input

end FftVector.Single
