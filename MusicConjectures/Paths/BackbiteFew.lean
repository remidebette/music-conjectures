module

public import MusicConjectures.Paths.BackbiteFewData
public import MusicConjectures.Paths.BackbiteTreeRing

/-!
# Steps 1 and q on a few numbers of notes

**Backbites link all rows** of the steps 1 and 5 on 12 notes, semitones and fourths
(`backbiteLinked_semitones_fourths`), 1 and 6 on 14 notes, 1 and 5 on 15, 1 and 7 on 16, 1 and 6 and
1 and 8 on 18. On 12 notes this was the last pair without a proof among those with
four neighbours that join all notes; the others are the smallest pairs that the theorems for
every number of notes (`BackbiteOneThree`, `BackbiteOneFour`, `BackbiteTwoThree`) leave, but for
3 and 5 on 15 notes and 1 and 5 on 18.

Each proof is two trees of cases (`BackbiteTree`), read modulo `n` and without induction: at most 6
backbites make a row lose a step of `q`. The kernel checks them (`BackbiteFewData`).

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open SimpleGraph Backbite.Tree

namespace Few

/-- The two certificates pass modulo `n`: first step 1, then first step `q`. -/
abbrev Passes (n q : ℕ) (a b : List ℕ) : Prop :=
  run (.mod n 0 1 q 1 q false 1 1) a [root (.mod n 0 1 q 1 q false 1 1)] = true ∧
    run (.mod n 0 1 q q 1 true 1 1) b [root (.mod n 0 1 q q 1 true 1 1)] = true

theorem Passes.linked {n q : ℕ} {a b : List ℕ} (h : Passes n q a b) (hn : 3 ≤ n) (hq : 0 < q)
    (hqn : q < n) : BackbiteLinked (Tree.steps n 1 q) := by
  have h1 : Low n 1 q 1 := low_mod h.1 (by omega) (by simp)
  exact backbiteLinked_one hn hq hqn h1 (low_mod h.2 (by omega) fun _ => h1)

theorem run12_5 : Passes 12 5 a12_5 b12_5 := by decide +kernel
theorem run14_6 : Passes 14 6 a14_6 b14_6 := by decide +kernel
theorem run15_5 : Passes 15 5 a15_5 b15_5 := by decide +kernel
theorem run16_7 : Passes 16 7 a16_7 b16_7 := by decide +kernel
theorem run18_6 : Passes 18 6 a18_6 b18_6 := by decide +kernel
theorem run18_8 : Passes 18 8 a18_8 b18_8 := by decide +kernel

end Few

open Few

/-- **Semitones and fourths**: on the 12 notes, backbites link all rows of steps 1 and 5. -/
theorem backbiteLinked_semitones_fourths :
    BackbiteLinked (circulantGraph ({1, 5} : Set (ZMod 12))) := by
  simpa [Tree.steps] using run12_5.linked (by decide) (by decide) (by decide)

/-- Steps 1 and 6 on 14 notes. -/
theorem backbiteLinked_one_six_fourteen :
    BackbiteLinked (circulantGraph ({1, 6} : Set (ZMod 14))) := by
  simpa [Tree.steps] using run14_6.linked (by decide) (by decide) (by decide)

/-- Steps 1 and 5 on 15 notes. -/
theorem backbiteLinked_one_five_fifteen :
    BackbiteLinked (circulantGraph ({1, 5} : Set (ZMod 15))) := by
  simpa [Tree.steps] using run15_5.linked (by decide) (by decide) (by decide)

/-- Steps 1 and 7 on 16 notes. -/
theorem backbiteLinked_one_seven_sixteen :
    BackbiteLinked (circulantGraph ({1, 7} : Set (ZMod 16))) := by
  simpa [Tree.steps] using run16_7.linked (by decide) (by decide) (by decide)

/-- Steps 1 and 6 on 18 notes. -/
theorem backbiteLinked_one_six_eighteen :
    BackbiteLinked (circulantGraph ({1, 6} : Set (ZMod 18))) := by
  simpa [Tree.steps] using run18_6.linked (by decide) (by decide) (by decide)

/-- Steps 1 and 8 on 18 notes. -/
theorem backbiteLinked_one_eight_eighteen :
    BackbiteLinked (circulantGraph ({1, 8} : Set (ZMod 18))) := by
  simpa [Tree.steps] using run18_8.linked (by decide) (by decide) (by decide)

end Backbite
