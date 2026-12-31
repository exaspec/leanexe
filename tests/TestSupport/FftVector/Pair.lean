module

public import TestSupport.FftVector.Inverse
public import TestSupport.FftVector.Setup
public import Library.Numerics.Fourier.Fft.RoundRadius
public import LeanExe.Encoding.Correctness
public import LeanExe.Encoding.RoundTrip

@[expose] public section

/-! Decoded files, arbitrary sequences of requests sharing a plan, and in-place round trips. -/

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open CodeLib.IEEE64 (Finite)

structure Executes (m : Wasm.Module) : Prop where
  forward : ∀ {α : Type} (env : HostEnv α) {A : Plan} {s : Store α} {x y : Array Float},
    Fits A x → Fits A y → Ready A s x y →
    Runs false env m 2 s A.args.reverse (fun last => Result A s last x y)
  backward : ∀ {α : Type} (env : HostEnv α) {A : Plan} {s : Store α} {x y : Array Float},
    Fits A x → Fits A y → Ready A s x y →
    Runs false env m 3 s A.args.reverse (fun last => InverseResult A s last x y)

structure Request where
  back : Bool
  x : Array Float
  y : Array Float

def Request.fits (r : Request) (A : Plan) := Fits A r.x ∧ Fits A r.y

def Repeated (m : Wasm.Module) (env : HostEnv α) (A : Plan) : List Request → Store α → Prop
  | [], s => A.Installed s
  | r :: more, s =>
    let first := A.loadRows r.x r.y s
    Frame A.toLayout s first ∧ Ready A first r.x r.y ∧
      Runs false env m (if r.back then 3 else 2) first A.args.reverse (fun last vs =>
        (if r.back then InverseResult else Result) A first last r.x r.y vs ∧
        Frame A.toLayout s last ∧ Repeated m env A more last)

variable {α : Type} {m : Wasm.Module} {A : Plan} {s : Store α} {x y : Array Float}

theorem Executes.all (h : Executes m) (env : HostEnv α) (rs : List Request)
    (fit : ∀ r ∈ rs, r.fits A) (setup : A.Installed s) : Repeated m env A rs s := by
  induction rs generalizing s with
  | nil => exact setup
  | cons r rs ih =>
    obtain ⟨fx, fy⟩ := fit r (by simp)
    obtain ⟨loaded, ready⟩ := Plan.load_ready setup r.x r.y
    refine ⟨loaded, ready, ?_⟩
    have fits := fun q hq => fit q (List.mem_cons_of_mem r hq)
    cases back : r.back
    · exact (h.forward env fx fy ready).mono fun last vs done =>
        let same := loaded.trans done.1
        ⟨done, same, ih fits ⟨same.2.1.symm ▸ setup.1, done.2.1.2⟩⟩
    · exact (h.backward env fx fy ready).mono fun last vs done =>
        let same := loaded.trans done.1
        ⟨done, same, ih fits ⟨same.2.1.symm ▸ setup.1, done.2.1.2⟩⟩

set_option exponentiation.threshold 4096

def Small (A : Plan) (x : Array Float) : Prop :=
  x.size = 2 * 2 ^ A.m ∧ (∀ v ∈ x, Finite v.toBits) ∧
    (∑ j ∈ Finset.range (2 ^ A.m), ‖sig x j‖) ≤ 2 ^ 970

def Recovered (A : Plan) (x : Array Float) : Prop :=
  (ifft (fft x)).size = x.size ∧ ∀ k < 2 ^ A.m, ApproxAt (ifft (fft x)) k (sig x k)
    ((72 * A.m + 4) / 2 ^ 53 * (∑ j ∈ Finset.range (2 ^ A.m), ‖sig x j‖) + 2 ^ A.m / 2 ^ 1070)

theorem Small.both (h : Small A x) : Fits A x ∧ Fits A (fft x) := by
  obtain ⟨size, fin, mass⟩ := h
  have hm : A.m ≤ 28 := by have := A.small; omega
  obtain ⟨ok, back⟩ := roundtrip_ready x A.m size hm fin mass
  have len : (fft x).size = 2 * 2 ^ A.m := fftWith_size _ _ _ _ size (by omega) ok
  exact ⟨⟨size, ok⟩, ⟨len, back⟩⟩

theorem Fits.recovered (fx : Fits A x) (bx : Fits A (fft x)) : Recovered A x := by
  have hm : A.m ≤ 28 := by have := A.small; omega
  exact ⟨(ifftWith_size _ _ _ A.m bx.1 (by omega) bx.2).trans fx.1.symm,
    roundtrip_radius x A.m fx.1 hm fx.2 bx.2⟩

def RoundTrip (m : Wasm.Module) (env : HostEnv α) (A : Plan) (s : Store α)
    (x y : Array Float) : Prop :=
  Runs false env m 2 s A.args.reverse (fun mid vs => Result A s mid x y vs ∧
    Runs false env m 3 mid A.args.reverse (fun last vals =>
      InverseResult A mid last (fft x) (fft y) vals ∧ Frame A.toLayout s last ∧
      Recovered A x ∧ Recovered A y))

theorem Executes.roundAccepted (h : Executes m) (env : HostEnv α)
    (fx : Fits A x) (fy : Fits A y) (bx : Fits A (fft x)) (by' : Fits A (fft y))
    (loaded : Ready A s x y) : RoundTrip m env A s x y := by
  apply (h.forward env fx fy loaded).mono
  intro mid vs out
  refine ⟨out, (h.backward env bx by' out.2.1).mono ?_⟩
  exact fun last vals inv => ⟨inv, out.1.trans inv.1, fx.recovered bx, fy.recovered by'⟩

theorem Executes.round (h : Executes m) (env : HostEnv α) (hx : Small A x) (hy : Small A y)
    (loaded : Ready A s x y) : RoundTrip m env A s x y :=
  h.roundAccepted env hx.both.1 hy.both.1 hx.both.2 hy.both.2 loaded

def VerifiedPair (file : ByteArray) : Prop :=
  Encoding.ValidBinary file ∧ ∃ m, Encoding.decode file = .ok m ∧ Encoding.Spec.Validity.Module m ∧
    m.exports = [{name := "fft", funcIdx := 2}, {name := "ifft", funcIdx := 3}] ∧
    m.memoryExports = [("memory", 0)] ∧ m.imports = [] ∧ m.startFunc = none ∧
    m.memory = some {pagesMin := 1} ∧ m.extraMemories = [] ∧ Executes m ∧
    (∀ {α : Type} (env : HostEnv α) (A : Plan) (rs : List Request) (s : Store α),
      A.Packed → A.stop.toNat ≤ s.mem.pages * 65536 → (∀ r ∈ rs, r.fits A) →
      LeanExe.ProofKit.Memory.WritesRange s (A.install s) A.phase A.stop.toNat ∧
      Repeated m env A rs (A.install s)) ∧
    (∀ {α : Type} (env : HostEnv α) (A : Plan) (s : Store α) (x y : Array Float),
      Fits A x → Fits A y → Fits A (fft x) → Fits A (fft y) → Ready A s x y → RoundTrip m env A s x y) ∧
    (∀ {α : Type} (env : HostEnv α) (A : Plan) (s : Store α) (x y : Array Float),
      Small A x → Small A y → Ready A s x y → RoundTrip m env A s x y)

theorem verify {step : Wasm.Function} {bytes : ByteArray} (code : HasStages (both step))
    (encoded : Encoding.encode (both step) = .ok bytes)
    (locals : ∀ f ∈ (both step).funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (valid : Encoding.Spec.Validity.Module (both step)) : VerifiedPair bytes := by
  have runs : Executes (both step) :=
    ⟨fun env => transform_at code rfl env, fun env => inverse_at code rfl rfl env⟩
  refine ⟨Encoding.encode_valid _ _ valid encoded, both step, Encoding.decode_encode _ _ locals encoded,
    valid, rfl, rfl, rfl, rfl, rfl, rfl, runs, ?_, fun env _ _ _ _ => runs.roundAccepted env,
    fun env _ _ _ _ => runs.round env⟩
  intro α env A rs s packed room fits
  obtain ⟨writes, ready⟩ := Plan.installed packed room
  exact ⟨writes, runs.all env rs fits ready⟩

end FftVector
