module

public import MusicConjectures.VoiceLeading.VoiceTours
public import MusicConjectures.VoiceLeading.VoiceToursData

/-!
# A closed tour of the 792 five-note chords of the twelve-note clock

**`hasClosedTour_twelve_five`**: the 792 chords of five distinct notes out of twelve can all be
played once each, one voice moving a half step at each step, coming back to the first chord. This
is the case `n = 12`, `k = 5` of Enns's Thm 1 (*Discrete Math.* 122 (1993) p. 154;
also Joichi–White, *Discrete Math.* 31 (1980) p. 29, for `k = 5`,
`n ≠ 7`); here it is not proved from the paper but checked on one tour.

Proof: as for three notes (`MusicConjectures.VoiceToursTwelve`), the tour
`VoiceToursData.tour12x5`, printed by `scripts/voice_tours.py lean` (a random backbite walk), is
checked by the kernel (`decide +kernel`, no `native_decide`) and given to
`hasClosedTour_of_list`. One check is done differently: **no chord twice**. Deciding
`List.Nodup` on the chords compares every pair, 313 236 comparisons of note sets, and took about
28 GB. Here each chord is read as the number `mask s = ∑ x ∈ s, 2 ^ x` (its 12-bit mask), and one
pass over the list keeps the masks already seen as the bits of a single number (`nodupBits`):
792 steps, each a few operations on numbers, which the kernel does with GMP. `nodupBits_spec`,
proved once, says a list that passes has no repeat; `List.Nodup.of_map` brings it back to the
chords (no need for the mask to be injective: two equal chords have equal masks).
-/

@[expose] public section

namespace MusicConjectures.VoiceTours

open MusicConjectures.VoiceToursData

/-! ### No repeat, in one pass -/

/-- **One pass for repeats**: walk the list, keeping the numbers already seen as the bits of
`acc`; fail at a number whose bit is already set. -/
def nodupBits : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => !acc.testBit a && nodupBits l (acc ||| 2 ^ a)

/-- A list that passes `nodupBits` has no repeat (and none of its numbers was in `acc`). -/
theorem nodupBits_spec : ∀ (l : List ℕ) (acc : ℕ), nodupBits l acc = true →
    l.Nodup ∧ ∀ a ∈ l, acc.testBit a = false
  | [], _, _ => by simp
  | a :: l, acc, h => by
    simp only [nodupBits, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨h1, h2⟩ := nodupBits_spec l _ h.2
    refine ⟨List.nodup_cons.2 ⟨fun ha => ?_, h1⟩, ?_⟩
    · have := h2 a ha
      simp [Nat.testBit_or, Nat.testBit_two_pow_self] at this
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · have := h2 b hb
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

/-- The **mask** of a set of notes: note `x` is bit `x`. -/
def mask {n : ℕ} (s : Finset (ZMod n)) : ℕ :=
  ∑ x ∈ s, 2 ^ x.val

/-- A list of note sets whose masks pass `nodupBits` has no repeat. -/
theorem nodup_of_nodupBits {α : Type*} (f : α → ℕ) (l : List α)
    (h : nodupBits (l.map f) 0 = true) : l.Nodup :=
  List.Nodup.of_map f (nodupBits_spec _ 0 h).1

/-! ### The tour -/

/-- The printed tour as chords: each entry with its proof of having five notes (an entry without
would be dropped, which the length check would catch). -/
def tour12x5Chords : List (Chord 12 5) :=
  tour12x5.filterMap fun s => if h : s.card = 5 then some ⟨s, h⟩ else none

theorem tour12x5_ne_nil : tour12x5Chords ≠ [] := by
  decide +kernel

theorem tour12x5_length : tour12x5Chords.length = Fintype.card (Chord 12 5) := by
  rw [Fintype.card_finset_len, ZMod.card]
  decide +kernel

theorem tour12x5_nodup : tour12x5Chords.Nodup :=
  nodup_of_nodupBits (fun c => mask c.1) _ (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tour12x5_chain : tour12x5Chords.IsChain (voiceGraph 12 5).Adj := by
  decide +kernel

theorem tour12x5_close :
    (voiceGraph 12 5).Adj (tour12x5Chords.getLast tour12x5_ne_nil)
      (tour12x5Chords.head tour12x5_ne_nil) := by
  decide +kernel

/-- **A closed tour of the 792 five-note chords on twelve notes.** -/
theorem hasClosedTour_twelve_five : HasClosedTour 12 5 :=
  hasClosedTour_of_list tour12x5Chords tour12x5_ne_nil tour12x5_nodup tour12x5_length
    (by rw [tour12x5_length, Fintype.card_finset_len, ZMod.card]; decide) tour12x5_chain
    tour12x5_close

end MusicConjectures.VoiceTours
