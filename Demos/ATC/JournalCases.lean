module

public import Demos.ATC.JournalProof

@[expose] public section

/-! Cases of the comparison of records.  Each case compares the reference record with a
candidate that differs from it in one way and evaluates both the program's verdict and the
specification's agreement by kernel evaluation, and some cases fix the state word and the code of
every call.  The configuration holds a version, a generation, and two parameter bytes, and the
first byte of each event names its kind: 1 a destination, 2 a rejected proposal, 3 an
observation.  The comparison reads none of these meanings.  The last cases give the program
malformed tokens, framing, and state words. -/

namespace Demos.ATC.Journal.Cases

/-- Version 2, generation 7, and two parameter bytes, the first of them zero. -/
def config : List UInt8 := [2, 7, 0, 1]

/-- A destination event. -/
def destination : List UInt8 := [1, 10, 20]

/-- A rejected proposal, with a zero byte inside. -/
def rejected : List UInt8 := [2, 0, 3]

/-- An observation. -/
def observation : List UInt8 := [3, 30, 40, 50]

/-- The retained record, with an empty third event. -/
def reference : Record := ⟨config, [destination, rejected, [], observation]⟩

/-- The tokens of the reference record. -/
theorem reference_tokens :
    encode reference =
      [2, 7, 0, 1, 256, 1, 10, 20, 256, 2, 0, 3, 256, 256, 3, 30, 40, 50, 256, 257] := by
  decide +kernel

/-- A candidate written out separately agrees, and the code is 1 at every call before the last
pair, where both records end. -/
theorem copy_agrees :
    let copy : Record := ⟨[2, 7, 0, 1], [[1, 10, 20], [2, 0, 3], [], [3, 30, 40, 50]]⟩
    compareRecords reference copy = 3 ∧ Agree reference copy ∧
      outputs (streams reference copy) =
        [(10, 1), (10, 1), (10, 1), (10, 1), (5, 1), (10, 1), (10, 1), (10, 1), (5, 1), (10, 1),
          (10, 1), (10, 1), (5, 1), (5, 1), (10, 1), (10, 1), (10, 1), (10, 1), (5, 1),
          (15, 3)] := by
  decide +kernel

/-- A longer candidate with one more event.  The reference ends at the twentieth pair, where the
candidate holds a byte, and the reference stream is padded. -/
theorem count_increased :
    let more : Record := ⟨config, [destination, rejected, [], observation, [3, 60]]⟩
    compareRecords reference more = 2 ∧ ¬ Agree reference more ∧
      (outputs (streams reference more)).map Prod.snd =
        List.replicate 19 1 ++ List.replicate 4 2 ∧
      (streams reference more).drop 19 = [(257, 3), (258, 60), (258, 256), (258, 257)] := by
  decide +kernel

/-- A shorter candidate that lost its last event matches every token of a prefix of the
reference: the code is 1, never 3, while the tokens agree, and 2 from the pair where the candidate
ends. -/
theorem last_event_lost :
    let short : Record := ⟨config, [destination, rejected, []]⟩
    compareRecords reference short = 2 ∧ ¬ Agree reference short ∧
      (outputs (streams reference short)).map Prod.snd =
        List.replicate 14 1 ++ List.replicate 6 2 ∧
      (streams reference short).drop 14 =
        [(3, 257), (30, 258), (40, 258), (50, 258), (256, 258), (257, 258)] := by
  decide +kernel

/-- The loss of an event in the middle. -/
theorem event_lost :
    let lost : Record := ⟨config, [destination, [], observation]⟩
    compareRecords reference lost = 2 ∧ ¬ Agree reference lost := by
  decide +kernel

/-- A repeated event. -/
theorem event_repeated :
    let repeated : Record := ⟨config, [destination, destination, rejected, [], observation]⟩
    compareRecords reference repeated = 2 ∧ ¬ Agree reference repeated := by
  decide +kernel

/-- Two events of equal length exchanged: the same number of events and the same length of
stream. -/
theorem events_reordered :
    let reordered : Record := ⟨config, [rejected, destination, [], observation]⟩
    compareRecords reference reordered = 2 ∧ ¬ Agree reference reordered ∧
      reordered.events.length = reference.events.length ∧
      (encode reordered).length = (encode reference).length := by
  decide +kernel

/-- An event replaced by an event of another kind with equal length. -/
theorem event_substituted :
    let substituted : Record := ⟨config, [destination, [3, 31, 41], [], observation]⟩
    compareRecords reference substituted = 2 ∧ ¬ Agree reference substituted ∧
      (encode substituted).length = (encode reference).length := by
  decide +kernel

/-- A destination changed in its last byte, with equal length. -/
theorem destination_changed :
    let redirected : Record := ⟨config, [[1, 10, 21], rejected, [], observation]⟩
    compareRecords reference redirected = 2 ∧ ¬ Agree reference redirected ∧
      (encode redirected).length = (encode reference).length := by
  decide +kernel

/-- A changed generation and a changed version, with the same events. -/
theorem configuration_changed :
    let generation : Record := ⟨[2, 8, 0, 1], reference.events⟩
    let version : Record := ⟨[3, 7, 0, 1], reference.events⟩
    compareRecords reference generation = 2 ∧ ¬ Agree reference generation ∧
      compareRecords reference version = 2 ∧ ¬ Agree reference version := by
  decide +kernel

/-- Changed framing with the same concatenated bytes, the same number of events, and the same
length of stream: a boundary moved between two events, and a boundary moved between the
configuration and the first event. -/
theorem framing_changed :
    let moved : Record := ⟨config, [[1, 10], [20, 2, 0, 3], [], observation]⟩
    let shifted : Record := ⟨[2, 7, 0, 1, 1], [[10, 20], rejected, [], observation]⟩
    (moved.config :: moved.events).flatten = (reference.config :: reference.events).flatten ∧
      moved.events.length = reference.events.length ∧
      (encode moved).length = (encode reference).length ∧
      compareRecords reference moved = 2 ∧ ¬ Agree reference moved ∧
      (shifted.config :: shifted.events).flatten =
        (reference.config :: reference.events).flatten ∧
      shifted.events.length = reference.events.length ∧
      (encode shifted).length = (encode reference).length ∧
      compareRecords reference shifted = 2 ∧ ¬ Agree reference shifted := by
  decide +kernel

/-- A zero byte is data: dropping it, changing the byte after it, appending one, or reading it as
a boundary between two events each changes the record. -/
theorem zero_byte_inside :
    let dropped : Record := ⟨config, [destination, [2, 3], [], observation]⟩
    let after : Record := ⟨config, [destination, [2, 0, 4], [], observation]⟩
    let appended : Record := ⟨config, [destination, rejected, [], [3, 30, 40, 50, 0]]⟩
    let separated : Record := ⟨config, [destination, [2], [3], [], observation]⟩
    compareRecords reference dropped = 2 ∧ ¬ Agree reference dropped ∧
      compareRecords reference after = 2 ∧ ¬ Agree reference after ∧
      compareRecords reference appended = 2 ∧ ¬ Agree reference appended ∧
      compareRecords reference separated = 2 ∧ ¬ Agree reference separated := by
  decide +kernel

/-- Empty events count: losing or adding one changes the record, and so does an empty event
against none, while records of empty events agree with themselves. -/
theorem empty_events :
    let emptyLost : Record := ⟨config, [destination, rejected, observation]⟩
    let emptyAdded : Record := ⟨config, [destination, rejected, [], [], observation]⟩
    let none : Record := ⟨[], []⟩
    let one : Record := ⟨[], [[]]⟩
    let two : Record := ⟨[], [[], []]⟩
    compareRecords reference emptyLost = 2 ∧ ¬ Agree reference emptyLost ∧
      compareRecords reference emptyAdded = 2 ∧ ¬ Agree reference emptyAdded ∧
      compareRecords none one = 2 ∧ ¬ Agree none one ∧
      compareRecords one two = 2 ∧ ¬ Agree one two ∧
      compareRecords none none = 3 ∧ compareRecords one one = 3 ∧ compareRecords two two = 3 ∧
      encode none = [256, 257] ∧ encode one = [256, 256, 257] := by
  decide +kernel

/-- The smallest example of the calls: the configuration `[7]` and one empty event, against
itself and against the record without the event. -/
theorem small_example :
    outputs (streams ⟨[7], [[]]⟩ ⟨[7], [[]]⟩) = [(10, 1), (5, 1), (5, 1), (15, 3)] ∧
      streams ⟨[7], [[]]⟩ ⟨[7], []⟩ = [(7, 7), (256, 256), (256, 257), (257, 258)] ∧
      outputs (streams ⟨[7], [[]]⟩ ⟨[7], []⟩) = [(10, 1), (5, 1), (29, 2), (31, 2)] := by
  decide +kernel

/-- The code of every state word below 34: 1 for 0, 5, and 10, 3 for 15, 2 for the reachable
words with the mismatch bit, and 0 for every other word, which `reachable` rejects. -/
theorem codes_of_words :
    (List.range 34).map (fun n => verdict (UInt64.ofNat n)) =
      [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3,
        0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0] ∧
      (List.range 34).filter (fun n => reachable (UInt64.ofNat n)) =
        [0, 5, 10, 15, 21, 22, 23, 25, 26, 27, 29, 30, 31] := by
  decide +kernel

/-- Tokens above 258 are invalid, in either stream and from any state word. -/
theorem malformed_tokens :
    feed 0 259 259 = (32, 0) ∧ feed 0 0 259 = (32, 0) ∧ feed 10 259 0 = (32, 0) ∧
      feed 0 0xFFFFFFFFFFFFFFFF 0 = (32, 0) ∧ feed 26 0 300 = (32, 0) := by
  decide +kernel

/-- Tokens that the framing does not allow: the end of the record before any frame and inside a
frame, padding before the end of the record, and any token but padding after it.  A mismatch
gives way to the invalid state. -/
theorem malformed_framing :
    feed 0 257 257 = (32, 0) ∧ feed 10 257 257 = (32, 0) ∧ feed 0 258 258 = (32, 0) ∧
      feed 5 258 258 = (32, 0) ∧ feed 10 258 258 = (32, 0) ∧ feed 15 0 0 = (32, 0) ∧
      feed 15 256 256 = (32, 0) ∧ feed 15 257 257 = (32, 0) ∧ feed 15 258 258 = (15, 3) ∧
      feed 26 257 0 = (32, 0) ∧ outputs [(256, 256), (257, 258)] = [(5, 1), (32, 0)] := by
  decide +kernel

/-- State words that no list of pairs reaches are invalid: above 32, a phase 0 beside a nonzero
phase, unequal phases without the mismatch bit, and the mismatch bit before any pair.  The
invalid state 32 stays invalid. -/
theorem malformed_states :
    feed 33 0 0 = (32, 0) ∧ feed 0xFFFFFFFFFFFFFFFF 0 0 = (32, 0) ∧ feed 1 0 0 = (32, 0) ∧
      feed 4 0 0 = (32, 0) ∧ feed 6 0 0 = (32, 0) ∧ feed 16 0 0 = (32, 0) ∧
      feed 32 0 0 = (32, 0) ∧ feed 32 256 256 = (32, 0) ∧
      verdict 33 = 0 ∧ verdict 6 = 0 ∧ verdict 0xFFFFFFFFFFFFFFFF = 0 := by
  decide +kernel

/-- After a malformed token, every later call reports invalid. -/
theorem invalid_absorbs :
    outputs [(259, 259), (0, 0), (256, 256), (257, 257)] =
      [(32, 0), (32, 0), (32, 0), (32, 0)] := by
  decide +kernel

end Demos.ATC.Journal.Cases
