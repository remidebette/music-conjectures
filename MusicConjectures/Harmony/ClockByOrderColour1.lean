module

public import MusicConjectures.Harmony.EndingsByOrder
public import MusicConjectures.Harmony.HarmonyClock
public import MusicConjectures.Harmony.LerdahlClock

/-!
# More of the harmony on every clock, by the order of the generator: the colour chords and modal cadences, orders 16 to 30

One of the four parts of `MusicConjectures.ClockByOrder`, in a module of its own so that the parts
are built side by side: each order below 31 is computed by `simp`.
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

set_option maxHeartbeats 16000000 in
theorem colour_of_large {n : ℕ} (g : ZMod n) (hm : 31 ≤ addOrderOf g) : colourHolds g := by
  simp only [colourHolds, Closes, leftOpen, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
    Key.tonicChord, List.foldl, Pile.settle]
  simp (disch := omega) [Pile.settle, waits, dep, depRel, inScale, Quality.chain, Mode.chain,
    iv_zero', iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Mode.tonicFamily,
    Quality.family, not_dvd_small g, List.filter_cons, Chord.mk.injEq]

set_option maxHeartbeats 64000000 in
/-- The colour chords and modal cadences on a generator of order 16 to 30. -/
theorem colour_orders_16_30 {n : ℕ} (g : ZMod n) (m : ℕ) (h : addOrderOf g = m) (h1 : 16 ≤ m)
    (h2 : m ≤ 30) : colourHolds g ↔ 3 ≤ m := by
  interval_cases m <;>
    · simp only [colourHolds, Closes, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
        Key.tonicChord, List.foldl, Pile.settle]
      simp [Pile.settle, waits, dep, depRel, inScale, Quality.chain, Mode.chain, iv_zero',
        iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Mode.tonicFamily,
        Quality.family, Chord.mk.injEq, h]

end ProgressionClock
