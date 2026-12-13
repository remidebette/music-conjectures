module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval

/-!
# Pivot chords on any pitch clock

`Modulation.lean` counts the triads two major keys share on the usual note clock: 7 with itself,
4 a fifth away, 2 two fifths away, none further. This file says why, on every note clock.

**Keys as windows along a chain.** Take a note clock of `n` notes and a generator `g` (the fifth,
7 of 12). Number the notes by their place on the chain of generators: the note `p` places up is
`p · g`. A key of `d` notes is a window of `d` places in a row (Hearsight's
`MusicSpec/ModeChain.lean`, `window`; the diatonic keys are the windows of 7 fifths). Two keys `t`
generators apart are two windows `t` places apart.

**Chords as shapes on the chain.** A chord is a set of places, read from its lowest: on the chain
of fifths a major triad is `{0, 1, 4}` (root, fifth, major third four fifths up), a minor triad
`{0, 3, 4}` (minor third, root, fifth), a diminished triad `{0, 3, 6}`. Its **width** `w` is its
highest place. A chord of width `w` lies in a window of `d` places at `d - w` places.

**Statements.**
* `card_shared`: on the chain read without end (no wrap), windows `t` places apart share
  `d - w - t` placements of a chord of width `w` (none once `t ≥ d - w`). For the three diatonic
  triads (`d = 7`, widths 4, 4, 6) that is `3 + 3 + 1 = 7`, then `2 + 2 = 4`, `1 + 1 = 2`, `0`:
  the count of `Modulation.lean`.
* `shared_twelve`, `shared_nineteen`, `shared_thirtyOne`: the same count on the clocks of 12, 19
  and 31 notes, with their fifths (7, 11 and 18 steps), for every distance between keys, around
  the clock: only the keys near on the chain share triads, on each clock.

The count on the chain without end is elementary; it is ours, not taken from a source.

## Sources

* J. Clough and J. Douthett, "Maximally even sets", J. Music Theory 35 (1991), 93–173: Def. 3.1,
  p. 144 (generated sets), Thm 3.1, pp. 148–149 (a maximally even set on a coprime clock is
  generated); `KnownResults/Combinatorics/MaximallyEven/Generated.lean`.
* N. Carey and D. Clampitt, "Aspects of well-formed scales", Music Theory Spectrum 11 (1989),
  187–206, p. 196 (well-formed scales, from a generator).
-/

@[expose] public section

namespace Pivots

/-- The places at which a chord of width `w` lies in the window of `d` places from `s`. -/
def placements (d w : ℕ) (s : ℤ) : Finset ℤ := Finset.Ico s (s + d - w)

/-- A window of `d` places holds `d - w` placements of a chord of width `w`. -/
theorem card_placements (d w : ℕ) (s : ℤ) : (placements d w s).card = d - w := by
  simp only [placements, Int.card_Ico]
  omega

/-- **Shared placements.** Two windows `t` places apart share `d - w - t` placements of a chord
of width `w`. -/
theorem card_shared (d w : ℕ) (s : ℤ) (t : ℕ) :
    (placements d w s ∩ placements d w (s + t)).card = d - w - t := by
  simp only [placements, Finset.Ico_inter_Ico, Int.card_Ico]
  omega

/-! ## On a note clock -/

/-- On a clock of `n` places (the chain of a generator of order `n`), the places, `0` to `n - 1`,
at which a chord of shape `sh` (its places, from `0`) lies in the window of `d` places from `s`
(`s < n`). -/
def onClock (n d s : ℕ) (sh : List ℕ) : List ℕ :=
  (List.range n).filter fun p => sh.all fun o => decide ((p + o + n - s) % n < d)

/-- How many placements of the chords of `shapes` two windows `t` places apart share (`t < n`). -/
def shared (n d : ℕ) (shapes : List (List ℕ)) (t : ℕ) : ℕ :=
  (shapes.map fun sh => ((onClock n d 0 sh).filter (· ∈ onClock n d t sh)).length).sum

/-- Major, minor and diminished triads on the chain of fifths (meantone: the major third is four
fifths up, on 12, 19 and 31 notes alike). -/
def triads : List (List ℕ) := [[0, 1, 4], [0, 3, 4], [0, 3, 6]]

/-- On 12 notes: 7 triads shared with the key itself, 4 one fifth away, 2 two fifths away, none
further (distances counted in fifths, up to 11). -/
theorem shared_twelve :
    (List.range 12).map (shared 12 7 triads) = [7, 4, 2, 0, 0, 0, 0, 0, 0, 0, 2, 4] := by
  decide

/-- On 19 notes, with its fifth of 11 steps: the same, keys being 19 fifths round. -/
theorem shared_nineteen :
    (List.range 19).map (shared 19 7 triads) =
      [7, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4] := by
  decide

/-- On 31 notes, with its fifth of 18 steps. -/
theorem shared_thirtyOne :
    (List.range 31).map (shared 31 7 triads) =
      [7, 4, 2] ++ List.replicate 26 0 ++ [2, 4] := by
  decide

/-- On the chain without end, the three diatonic triads give 7, 4, 2, 0, 0. -/
theorem shared_chain :
    (List.range 5).map (fun t => (7 - 4 - t) + (7 - 4 - t) + (7 - 6 - t)) =
      [7, 4, 2, 0, 0] := by
  decide

end Pivots
