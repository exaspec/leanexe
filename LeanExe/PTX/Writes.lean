module

public import LeanExe.PTX.Launch

@[expose] public section

namespace LeanExe.PTX

def Launch.Writes (L : Launch) (g i : Nat) (v : UInt64) :=
  Event.write i v ∈ (L.events (inputOracle L.inputs) g).1

theorem Launch.writes_iff {L : Launch} {g i : Nat} {v : UInt64} :
    L.Writes g i v ↔ (i,v) ∈ writesOf (L.events (inputOracle L.inputs) g).1 := by
  constructor
  · intro h
    obtain ⟨_,get⟩ := List.mem_iff_getElem?.mp h
    exact mem_writesOf get
  · intro h
    exact List.mem_iff_getElem?.mpr (writesOf_mem h)

/-- The threads may write several output words.  Repeated writes within a thread
must agree with the requested value. -/
theorem Launch.meets_of_writes (L : Launch) (out : Array UInt64)
    (size : out.size = L.output.size)
    (done : ∀ g < L.threads, (L.events (inputOracle L.inputs) g).2 = true)
    (cover : ∀ i < L.output.size, ∃ g < L.threads, ∃ v, L.Writes g i v)
    (values : ∀ g < L.threads, ∀ i v, L.Writes g i v → out[i]? = some v)
    (free : L.RaceFree) : L.Meets out := by
  have seq := L.seq_some (fun g => (L.events (inputOracle L.inputs) g).1)
    (fun g hg => Prod.ext rfl (done g hg))
  refine L.meets ?_ free
  rw [seq]
  congr 1
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < L.output.size
  · rcases L.output_word seq free hi with ⟨g,p,v,hg,hp,get,_⟩ | ⟨absent,_⟩
    · exact get.trans (values g hg i v (List.mem_iff_getElem?.mpr ⟨p,hp⟩)).symm
    · obtain ⟨g,hg,v,hit⟩ := cover i hi
      obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp hit
      exact absurd hp (absent g p v hg)
  · rw [Array.getElem?_eq_none (by simpa using hi),Array.getElem?_eq_none (by omega)]

#print axioms Launch.meets_of_writes

end LeanExe.PTX
