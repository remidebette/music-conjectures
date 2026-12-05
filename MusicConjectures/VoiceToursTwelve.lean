import MusicConjectures.VoiceTours
import MusicConjectures.VoiceToursData

/-!
# A closed tour of the 220 three-note chords of the twelve-note clock

**`hasClosedTour_twelve_three`**: the 220 chords of three distinct notes out of twelve can all be
played once each, one voice moving a half step at each step, coming back to the first chord. This
is the case `n = 12`, `k = 3` of Enns's Thm 1 (*Discrete Math.* 122 (1993) p. 154, read by our
bibliography search; also Joichi–White, *Discrete Math.* 31 (1980), for every `n` with
`k = 3`); here it is not proved from the paper but checked on one tour.

Proof: the tour `VoiceToursData.tour12x3`, printed by `scripts/voice_tours.py lean` (a random
backbite walk), is checked by the kernel (`decide +kernel`, no `native_decide`): every move, the
move back to the start, no chord twice, 220 chords. `exists_isHamiltonianCycle_of_list` makes the
cycle of Mathlib's walks.
-/

namespace MusicConjectures.VoiceTours

open MusicConjectures.VoiceToursData

/-- The printed tour as chords: each entry with its proof of having three notes (an entry without
would be dropped, which the length check would catch). -/
def tour12x3Chords : List (Chord 12 3) :=
  tour12x3.filterMap fun s => if h : s.card = 3 then some ⟨s, h⟩ else none

theorem tour12x3_ne_nil : tour12x3Chords ≠ [] := by
  decide +kernel

theorem tour12x3_length : tour12x3Chords.length = Fintype.card (Chord 12 3) := by
  rw [Fintype.card_finset_len, ZMod.card]
  decide +kernel

set_option maxRecDepth 100000 in
theorem tour12x3_nodup : tour12x3Chords.Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tour12x3_chain : tour12x3Chords.IsChain (voiceGraph 12 3).Adj := by
  decide +kernel

theorem tour12x3_close :
    (voiceGraph 12 3).Adj (tour12x3Chords.getLast tour12x3_ne_nil)
      (tour12x3Chords.head tour12x3_ne_nil) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tour12x3_edge :
    s(tour12x3Chords.getLast tour12x3_ne_nil, tour12x3Chords.head tour12x3_ne_nil) ∉
      List.zipWith (s(·, ·)) tour12x3Chords tour12x3Chords.tail := by
  decide +kernel

/-- **A closed tour of the 220 three-note chords on twelve notes.** -/
theorem hasClosedTour_twelve_three : HasClosedTour 12 3 :=
  exists_isHamiltonianCycle_of_list tour12x3Chords tour12x3_ne_nil tour12x3_nodup
    tour12x3_length tour12x3_chain tour12x3_close tour12x3_edge

end MusicConjectures.VoiceTours
