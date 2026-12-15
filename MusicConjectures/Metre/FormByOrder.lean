module

public import MusicConjectures.Metre.FormByOrder.Checks0
public import MusicConjectures.Metre.FormByOrder.Checks1
public import MusicConjectures.Metre.FormByOrder.Checks2
public import MusicConjectures.Metre.FormByOrder.Checks3

/-!
# The form examples on every note clock

`FormClock.formHolds g` gathers 25 examples on a note clock with generator `g`: slash chords and
the cadential six-four, pedals, the weight of a tonic by its inversion, pivot chords, a piece in
sections, the implied home, the timed home, the four cadences, the period, and where a loop rests.
They hold on 12, 19 and 31 notes (`form_twelve`, …). This file proves them on **every** clock
whose generator goes round in at least 9 moves (`form_of_order`); below 9 moves some fail.

The argument reads a small clock inside the clock of `g`.

* **A faithful map** (`Faithful`): an additive map `φ` from the clock of `a` notes (generator `1`)
  into the clock of `g`, with `φ 1 = g`, that sends no nonzero integer up to 45 to `0`. Every
  test the functions make compares two places within 45 of each other, so through `φ` they all
  give the same answers (`dep_via`, `closes_via`, `reading_via`, `pivots_via`, `cadenceOf_via`,
  `restsOn_via`, `homeScore_via`, …), as long as the chords lie within 12 places of the tonic
  `0` and the keys within 18 (`NearC`, `NearK`). The pile only ever compares chords it was given
  (`Pile.pileOf_map_mem`).
* **Keys far from the chords lose** (`Far`): a key with no chord root in its scale scores at most
  `2` in each of the three best-key searches. Every key of the clock of `g` is either the image
  of a key within 18 places or such a far key (`near_or_far`), so a strict win among the
  `37 × 6` near keys of the small clock is a win on the clock of `g` (`best_via`).
* **Two small clocks.** If `g` goes round in `m` moves, the chain of `g` is a copy of the clock
  of `m` notes (`chainMap`, faithful for every `m`); if `m ≥ 46`, the integers themselves (the
  clock of `0` notes, `intMap`) are faithful. So everything rests on one finite check
  (`formChecks`) on the clocks of 9 to 45 notes and on the integers. The definitions and the
  transfer are in `FormByOrderBase`; the checks are split over `FormByOrderChecks0` …
  `FormByOrderChecks3` so that they are built side by side.
-/

@[expose] public section

noncomputable section

namespace ProgressionClock

/-- The check on every clock of 9 to 45 notes. -/
theorem formChecks_small (m : ℕ) (h1 : 9 ≤ m) (h2 : m ≤ 45) : formChecks m = true := by
  rcases Nat.lt_or_ge m 19 with h | h
  · exact formChecks_9_18 m h1 (by omega)
  rcases Nat.lt_or_ge m 28 with h' | h'
  · exact formChecks_19_27 m h (by omega)
  rcases Nat.lt_or_ge m 37 with h'' | h''
  · exact formChecks_28_36 m h' (by omega)
  exact formChecks_37_45 m h'' h2

/-- **The form examples on every clock**: on any note clock and with any generator going round in
at least 9 moves, the bass, sections, phrase endings and loop readings of `formHolds` come out as
on 12 notes. -/
theorem form_of_order {n : ℕ} [NeZero n] (g : ZMod n) (h : 9 ≤ addOrderOf g) : formHolds g := by
  by_cases hl : 46 ≤ addOrderOf g
  · exact (faithful_int g hl).formHolds_of_checks formChecks_int
  · exact (faithful_chainMap g).formHolds_of_checks (formChecks_small _ h (by omega))

end ProgressionClock

end
