module

public import MusicConjectures.Paths.BackbiteOneThree
public import MusicConjectures.Paths.BackbiteThirdsFew
public import MusicConjectures.Paths.BackbiteThirdsFew25
public import MusicConjectures.Paths.BackbiteThirdsFew26
public import MusicConjectures.Paths.BackbiteThirdsFew27
public import MusicConjectures.Paths.BackbiteThirdsFew28
public import MusicConjectures.Paths.BackbiteThirdsFew29
public import MusicConjectures.Paths.BackbiteThirdsFew30
public import MusicConjectures.Paths.BackbiteThirdsFew31
public import MusicConjectures.Paths.BackbiteThirdsFew32To33
public import MusicConjectures.Paths.BackbiteThirdsFew34To37
public import MusicConjectures.Paths.BackbiteThirdsFew38To43

/-!
# Steps 3 and 4: every number of notes

**Backbites link all rows of minor and major thirds, for every number of notes**
(`backbiteLinked_three_four`); so do they for the steps `3 u` and `4 u` when `u` is coprime to `n`
(`backbiteLinked_mul_three_four`). Three proofs meet here: one book of cases for each number up
to 24 (`backbiteLinked_thirds_of_le_24`), the two general books from 44 on
(`backbiteLinked_thirds_of_le`), and between them the general books with, for each number of notes,
the cases that go round the ring done again (`BackbiteThirdsWrap`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open SimpleGraph Backbite.Tree

/-- **Steps 3 and 4**, minor and major thirds in semitones: backbites link all rows, on any number
of notes from 5 on. -/
theorem backbiteLinked_thirds {n : ℕ} (h : 5 ≤ n) : BackbiteLinked (Tree.steps n 3 4) := by
  rcases Nat.lt_or_ge n 25 with h1 | h1
  · exact backbiteLinked_thirds_of_le_24 h (by omega)
  rcases Nat.lt_or_ge n 44 with h2 | h2
  · interval_cases n
    exacts [Thirds.linked25, Thirds.linked26, Thirds.linked27, Thirds.linked28, Thirds.linked29,
      Thirds.linked30, Thirds.linked31, Thirds.linked32, Thirds.linked33, Thirds.linked34,
      Thirds.linked35, Thirds.linked36, Thirds.linked37, Thirds.linked38, Thirds.linked39,
      Thirds.linked40, Thirds.linked41, Thirds.linked42, Thirds.linked43]
  · exact backbiteLinked_thirds_of_le h2

/-- **Steps 3 and 4, on any number of notes**: backbites link all rows. (For `n = 0` the notes are
the integers, and there is no row.) -/
theorem backbiteLinked_three_four (n : ℕ) :
    BackbiteLinked (circulantGraph ({3, 4} : Set (ZMod n))) := by
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · simpa [Tree.steps] using backbiteLinked_zero (p := 3) (q := 4)
    iterate 4 exact backbiteLinked_of_ore _ (by decide)
  · simpa [Tree.steps] using backbiteLinked_thirds h

/-- **Steps `3 u` and `4 u`**, when `u` is coprime to the number of notes. -/
theorem backbiteLinked_mul_three_four {n : ℕ} (u : (ZMod n)ˣ) :
    BackbiteLinked (circulantGraph ({u.val * 3, u.val * 4} : Set (ZMod n))) :=
  backbiteLinked_mul (backbiteLinked_three_four n) u

end Backbite
