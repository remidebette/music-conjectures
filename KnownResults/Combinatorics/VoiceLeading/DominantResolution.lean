module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Basic

/-!
# Dominant chords and how they resolve, in every key

**In music.** The tension of a dominant seventh chord is its *tritone* (its third and seventh, B
and F in G7). Its usual resolution moves those two notes by a half step each, inward, onto the
root and third of the tonic (B → C, F → E); the fifth falls a whole step to the root (D → C) and
the bass falls a fifth (G → C). Applied dominants (V/X) do the same towards any chord X. The
*tritone substitute* (D♭7 for G7) is the dominant seventh a tritone away: it holds the same
tritone, and it is the only other dominant seventh that does; it reaches the tonic with every
note moving a half step. The diminished seventh chord on the leading tone (B D F A♭) is the
dominant ninth with its root left out, and it repeats itself every minor third, so it can lead to
four keys.

All statements are for every key `X : ZMod 12` (the tonic of the resolution; `X + 7` its
dominant), hence for every applied dominant too. Notes are named by members: `dom7 r` lists the
root, third, fifth and seventh of the dominant seventh on `r`.

## Statements

* `dom7_default_resolution`: in V7 → I (and V7 → i), seventh down a half step to the third
  (a whole step in minor), third up a half step to the root, fifth down a whole step to the root,
  bass down a fifth.
* `dom7_tritone`: the third and seventh of `dom7 r` are a tritone apart, and the same two notes
  are the seventh and third of `dom7 (r + 6)`.
* `dom7_tritone_iff`: the dominant sevenths holding both notes of that tritone are exactly
  `dom7 r` and `dom7 (r + 6)`.
* `tritoneSub_halfSteps`: every note of `dom7 (X + 1)` is a half step from a note of the major
  triad on `X`.
* `dim7_eq_dom7b9_erase_root`: the diminished seventh on `X + 11` is the dominant ninth on
  `X + 7` (minor ninth) without its root.
* `dim7_add_three`: a diminished seventh chord is unchanged by a minor third.

## Sources

* M. Gotham, K. Gullings, C. Hamm, B. Hughes, B. Jarvis, M. Lavengood, J. Peterson, *Open Music
  Theory*, version 2 (CC BY-SA 4.0): "Strengthening endings with V7", pp. 386–387 (the default
  resolution of V7 and the tendencies of its notes, Example 4); "Tonicization", pp. 440 and 442
  (applied dominant and leading-tone chords), p. 444 (they resolve as in their own key);
  "Substitutions", p. 558 (the tritone substitute shares the tritone, and resolves down by a
  minor second).
-/

@[expose] public section

namespace DominantResolution

/-- The dominant seventh on `r`: root, major third, fifth, minor seventh. -/
def dom7 (r : ZMod 12) : Finset (ZMod 12) := {r, r + 4, r + 7, r + 10}

/-- The major triad on `r`. -/
def major (r : ZMod 12) : Finset (ZMod 12) := {r, r + 4, r + 7}

/-- The diminished seventh chord on `r`. -/
def dim7 (r : ZMod 12) : Finset (ZMod 12) := {r, r + 3, r + 6, r + 9}

/-- The dominant (minor) ninth on `r`. -/
def dom7b9 (r : ZMod 12) : Finset (ZMod 12) := {r, r + 4, r + 7, r + 10, r + 13}

/-- **The default resolution of V7 to I**, in every key `X`: the seventh `X + 5` falls a half step
to the third `X + 4` (a whole step to `X + 3` in minor), the third `X + 11` rises a half step to
the root, the fifth `X + 2` falls a whole step to the root, the bass `X + 7` falls a fifth. -/
theorem dom7_default_resolution : ∀ X : ZMod 12,
    (X + 7) + 10 - 1 = X + 4 ∧ (X + 7) + 10 - 2 = X + 3 ∧ (X + 7) + 4 + 1 = X ∧
      (X + 7) + 7 - 2 = X ∧ (X + 7) - 7 = X := by
  decide

/-- The third and seventh of a dominant seventh are a tritone apart, and they are the seventh and
third of the dominant seventh a tritone away. -/
theorem dom7_tritone : ∀ r : ZMod 12,
    (r + 10) - (r + 4) = 6 ∧ (r + 6) + 10 = r + 4 ∧ (r + 6) + 4 = r + 10 := by
  decide

/-- **Exactly two dominant sevenths hold a given tritone**: `dom7 s` contains both `r + 4` and
`r + 10` exactly when `s = r` or `s = r + 6`. So the tritone substitute is the only other
dominant seventh with the same tension. -/
theorem dom7_tritone_iff : ∀ r s : ZMod 12,
    (r + 4 ∈ dom7 s ∧ r + 10 ∈ dom7 s) ↔ (s = r ∨ s = r + 6) := by
  decide

/-- **The tritone substitute resolves by half steps only**: every note of the dominant seventh on
`X + 1` (D♭7 for C) is a half step from a note of the major triad on `X`. -/
theorem tritoneSub_halfSteps : ∀ X : ZMod 12, ∀ n ∈ dom7 (X + 1),
    ∃ m ∈ major X, n - m = 1 ∨ m - n = 1 := by
  decide

/-- **The leading-tone diminished seventh is the dominant ninth without its root.** -/
theorem dim7_eq_dom7b9_erase_root :
    ∀ X : ZMod 12, dim7 (X + 11) = (dom7b9 (X + 7)).erase (X + 7) := by
  decide

/-- **A diminished seventh chord repeats every minor third**, so the one on `X + 11` is also the
leading-tone chord of `X + 3`, `X + 6` and `X + 9`. -/
theorem dim7_add_three : ∀ r : ZMod 12, dim7 (r + 3) = dim7 r := by
  decide

end DominantResolution
