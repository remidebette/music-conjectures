module

public import MusicConjectures.Harmony.EndingsByOrder
public import MusicConjectures.Harmony.HarmonyClock
public import MusicConjectures.Harmony.LerdahlClock

/-!
# More of the harmony on every clock, by the order of the generator: the colour chords and modal cadences, orders 1 to 15

One of the four parts of `MusicConjectures.ClockByOrder`, in a module of its own so that the parts
are built side by side: each order below 31 is computed by `simp`.
-/

@[expose] public section

namespace ProgressionClock

open Progression (Quality Mode Rule Family)

set_option maxHeartbeats 64000000 in
/-- The colour chords and modal cadences on a generator of order 1 to 15. -/
theorem colour_orders_1_15 {n : ℕ} (g : ZMod n) (m : ℕ) (h : addOrderOf g = m) (h1 : 1 ≤ m)
    (h2 : m ≤ 15) : colourHolds g ↔ 3 ≤ m := by
  interval_cases m <;>
    · simp only [colourHolds, Closes, pileOf, Pile.pileOf, Pile.step, waits, dep, ch,
        Key.tonicChord, List.foldl, Pile.settle]
      simp [Pile.settle, waits, dep, depRel, inScale, Quality.chain, Mode.chain, iv_zero',
        iv_sub', iv_add', neg_iv, iv_eq_iv, iv_eq_zero, zero_eq_iv, Mode.tonicFamily,
        Quality.family, Chord.mk.injEq, h]

end ProgressionClock
