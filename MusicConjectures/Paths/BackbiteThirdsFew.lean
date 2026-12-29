module

public import MusicConjectures.Paths.BackbiteThirdsRing15To19
public import MusicConjectures.Paths.BackbiteThirdsRing20To21
public import MusicConjectures.Paths.BackbiteThirdsRing22
public import MusicConjectures.Paths.BackbiteThirdsRing23
public import MusicConjectures.Paths.BackbiteThirdsRing24
public import MusicConjectures.Paths.BackbiteThirdsRing5To14

/-!
# Steps 3 and 4: from 5 to 24 notes

Backbites link all rows of minor and major thirds on 5 to 24 notes
(`backbiteLinked_thirds_of_le_24`), one book of cases for each number of notes. For 47 notes or
more, see `backbiteLinked_thirds_of_le`.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

/-- **Steps 3 and 4 on 5 to 24 notes**: backbites link all rows. -/
theorem backbiteLinked_thirds_of_le_24 {n : ℕ} (h : 5 ≤ n) (h' : n ≤ 24) :
    BackbiteLinked (Tree.steps n 3 4) := by
  interval_cases n
  exacts [Thirds.linked5, Thirds.linked6, Thirds.linked7, Thirds.linked8, Thirds.linked9,
    Thirds.linked10, Thirds.linked11, Thirds.linked12, Thirds.linked13, Thirds.linked14,
    Thirds.linked15, Thirds.linked16, Thirds.linked17, Thirds.linked18, Thirds.linked19,
    Thirds.linked20, Thirds.linked21, Thirds.linked22, Thirds.linked23, Thirds.linked24]

end Backbite
