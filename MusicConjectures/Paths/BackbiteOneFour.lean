module

public import MusicConjectures.Paths.BackbiteOneFourData
public import MusicConjectures.Paths.BackbiteTreeRing

/-!
# Steps 1 and 4, on any number of notes

**On a ring of `n` notes where a note moves by 1 or by 4, backbites link all rows, for every `n`**
(`backbiteLinked_one_four`); so do they for the steps `u` and `4 u` when the step `u` reaches every
note (`backbiteLinked_mul_four`). On 12 notes, `u = 1` gives the rows by semitones and major thirds,
and `u = 5` those by fourths and major thirds (`backbiteLinked_fourths_majorThirds`).

The joints of a row are its steps of 4. `BackbiteTree` has the argument, a tree of cases with
induction, and the kernel checks the trees here (`BackbiteOneFourData`): first the rows that begin
with a step of 1, then those that begin with a step of 4. One tree serves 26 notes or more, on the
integers for 36 or more and read modulo `n` below; from 8 to 25 notes each number has its own. Up to
7 notes Ore's condition is enough (`BackbiteOre`), and on 5 the steps of 4 are steps of 1.

The question is A. Kazazi's, *Connectivity of the reconfiguration graph of Hamiltonian paths*,
arXiv:2610.05068, p. 1; the proof is ours.
-/

@[expose] public section

namespace Backbite

open SimpleGraph Backbite.Tree

namespace OneFour

/-- First step 1: what the machine needs on the integers. -/
def onInt : Par := ⟨80, 0, 25, 55, 40, 1, 4, 1, 4, false, 1, 5⟩

/-- First step 4, the rows that begin with a step of 1 being settled. -/
def onInt' : Par := ⟨80, 0, 25, 55, 40, 1, 4, 4, 1, true, 1, 1⟩

/-- The certificate `ops` passes modulo `n`, for the first step 1. -/
abbrev Passes (n e : ℕ) (ops : List ℕ) : Prop :=
  run (.mod n e 1 4 1 4 false 1 5) ops [root (.mod n e 1 4 1 4 false 1 5)] = true

/-- The same for the first step 4. -/
abbrev Passes' (n e : ℕ) (ops : List ℕ) : Prop :=
  run (.mod n e 1 4 4 1 true 1 1) ops [root (.mod n e 1 4 4 1 true 1 1)] = true

theorem run_a : run onInt a [root onInt] = true := by decide +kernel
theorem run_b : run onInt' b [root onInt'] = true := by decide +kernel

theorem run_a8 : Passes 8 0 a8 := by decide +kernel
theorem run_b8 : Passes' 8 0 b8 := by decide +kernel
theorem run_a9 : Passes 9 0 a9 := by decide +kernel
theorem run_b9 : Passes' 9 0 b9 := by decide +kernel
theorem run_a10 : Passes 10 0 a10 := by decide +kernel
theorem run_b10 : Passes' 10 0 b10 := by decide +kernel
theorem run_a11 : Passes 11 0 a11 := by decide +kernel
theorem run_b11 : Passes' 11 0 b11 := by decide +kernel
theorem run_a12 : Passes 12 0 a12 := by decide +kernel
theorem run_b12 : Passes' 12 0 b12 := by decide +kernel
theorem run_a13 : Passes 13 0 a13 := by decide +kernel
theorem run_b13 : Passes' 13 0 b13 := by decide +kernel
theorem run_a14 : Passes 14 0 a14 := by decide +kernel
theorem run_b14 : Passes' 14 0 b14 := by decide +kernel
theorem run_a15 : Passes 15 0 a15 := by decide +kernel
theorem run_b15 : Passes' 15 0 b15 := by decide +kernel
theorem run_a16 : Passes 16 0 a16 := by decide +kernel
theorem run_b16 : Passes' 16 0 b16 := by decide +kernel
theorem run_a17 : Passes 17 0 a17 := by decide +kernel
theorem run_b17 : Passes' 17 0 b17 := by decide +kernel
theorem run_a18 : Passes 18 0 a18 := by decide +kernel
theorem run_b18 : Passes' 18 14 b := by decide +kernel
theorem run_a19 : Passes 19 0 a19 := by decide +kernel
theorem run_b19 : Passes' 19 17 b := by decide +kernel
theorem run_a20 : Passes 20 0 a20 := by decide +kernel
theorem run_b20 : Passes' 20 0 b := by decide +kernel
theorem run_a21 : Passes 21 0 a21 := by decide +kernel
theorem run_b21 : Passes' 21 2 b := by decide +kernel
theorem run_a22 : Passes 22 0 a22 := by decide +kernel
theorem run_b22 : Passes' 22 4 b := by decide +kernel
theorem run_a23 : Passes 23 0 a23 := by decide +kernel
theorem run_b23 : Passes' 23 6 b := by decide +kernel
theorem run_a24 : Passes 24 0 a24 := by decide +kernel
theorem run_b24 : Passes' 24 8 b := by decide +kernel
theorem run_a25 : Passes 25 0 a25 := by decide +kernel
theorem run_b25 : Passes' 25 10 b := by decide +kernel
theorem run_a26 : Passes 26 12 a := by decide +kernel
theorem run_b26 : Passes' 26 12 b := by decide +kernel
theorem run_a27 : Passes 27 14 a := by decide +kernel
theorem run_b27 : Passes' 27 14 b := by decide +kernel
theorem run_a28 : Passes 28 16 a := by decide +kernel
theorem run_b28 : Passes' 28 16 b := by decide +kernel
theorem run_a29 : Passes 29 18 a := by decide +kernel
theorem run_b29 : Passes' 29 18 b := by decide +kernel
theorem run_a30 : Passes 30 20 a := by decide +kernel
theorem run_b30 : Passes' 30 20 b := by decide +kernel
theorem run_a31 : Passes 31 22 a := by decide +kernel
theorem run_b31 : Passes' 31 22 b := by decide +kernel
theorem run_a32 : Passes 32 24 a := by decide +kernel
theorem run_b32 : Passes' 32 24 b := by decide +kernel
theorem run_a33 : Passes 33 26 a := by decide +kernel
theorem run_b33 : Passes' 33 26 b := by decide +kernel
theorem run_a34 : Passes 34 28 a := by decide +kernel
theorem run_b34 : Passes' 34 28 b := by decide +kernel
theorem run_a35 : Passes 35 30 a := by decide +kernel
theorem run_b35 : Passes' 35 30 b := by decide +kernel

end OneFour

open OneFour in
/-- **Steps 1 and 4, on any number of notes**: backbites link all rows. (For `n = 0` the notes are
the integers, and there is no row.) -/
theorem backbiteLinked_one_four (n : ℕ) :
    BackbiteLinked (circulantGraph ({1, 4} : Set (ZMod n))) := by
  suffices BackbiteLinked (Tree.steps n 1 4) by simpa [Tree.steps] using this
  rcases Nat.lt_or_ge n 8 with h8 | h8
  · obtain rfl | h0 := Nat.eq_zero_or_pos n
    · exact backbiteLinked_zero
    obtain rfl | h5 := eq_or_ne n 5
    · -- the steps of 1 alone
      have e : Tree.steps 5 1 4 = rails 5 1 := by
        ext v w; revert v w; simp only [circulantGraph, fromRel_adj]; decide
      rw [e]
      exact fun l m hl hm => (isLoop_rails_one (by omega)).linked_of_isHamPath le_rfl hl hm
    interval_cases n <;> first | exact absurd rfl h5 | exact backbiteLinked_of_ore _ (by decide)
  have key : ∀ e ops e' ops', Passes n e ops → Passes' n e' ops' →
      BackbiteLinked (Tree.steps n 1 4) := fun _ _ _ _ h h' => by
    have h1 := low_mod h (by omega) (by simp)
    exact backbiteLinked_one (by omega) (by omega) (by omega) h1
      (low_mod h' (by omega) fun _ => h1)
  rcases Nat.lt_or_ge n 36 with h36 | h36
  · interval_cases n
    · exact key _ _ _ _ run_a8 run_b8
    · exact key _ _ _ _ run_a9 run_b9
    · exact key _ _ _ _ run_a10 run_b10
    · exact key _ _ _ _ run_a11 run_b11
    · exact key _ _ _ _ run_a12 run_b12
    · exact key _ _ _ _ run_a13 run_b13
    · exact key _ _ _ _ run_a14 run_b14
    · exact key _ _ _ _ run_a15 run_b15
    · exact key _ _ _ _ run_a16 run_b16
    · exact key _ _ _ _ run_a17 run_b17
    · exact key _ _ _ _ run_a18 run_b18
    · exact key _ _ _ _ run_a19 run_b19
    · exact key _ _ _ _ run_a20 run_b20
    · exact key _ _ _ _ run_a21 run_b21
    · exact key _ _ _ _ run_a22 run_b22
    · exact key _ _ _ _ run_a23 run_b23
    · exact key _ _ _ _ run_a24 run_b24
    · exact key _ _ _ _ run_a25 run_b25
    · exact key _ _ _ _ run_a26 run_b26
    · exact key _ _ _ _ run_a27 run_b27
    · exact key _ _ _ _ run_a28 run_b28
    · exact key _ _ _ _ run_a29 run_b29
    · exact key _ _ _ _ run_a30 run_b30
    · exact key _ _ _ _ run_a31 run_b31
    · exact key _ _ _ _ run_a32 run_b32
    · exact key _ _ _ _ run_a33 run_b33
    · exact key _ _ _ _ run_a34 run_b34
    · exact key _ _ _ _ run_a35 run_b35
  · have h1 : Low n 1 4 1 := low_int (R := 5) run_a (by constructor <;> decide) (by decide)
      (by decide) (by change 35 < n; omega) (by simp [onInt])
    exact backbiteLinked_one (by omega) (by omega) (by omega) h1
      (low_int (R := 5) run_b (by constructor <;> decide) (by decide) (by decide)
        (by change 35 < n; omega) fun _ => h1)

/-- **Steps `u` and `4 u`**, when `u` is coprime to the number of notes. -/
theorem backbiteLinked_mul_four {n : ℕ} (u : (ZMod n)ˣ) :
    BackbiteLinked (circulantGraph ({u.val, u.val * 4} : Set (ZMod n))) := by
  simpa using backbiteLinked_mul (q := 4) (by simpa [Tree.steps] using backbiteLinked_one_four n) u

/-- **Fourths and major thirds**: on the 12 notes, backbites link all rows of steps 5 and 4. -/
theorem backbiteLinked_fourths_majorThirds :
    BackbiteLinked (circulantGraph ({5, 4} : Set (ZMod 12))) := by
  have h := backbiteLinked_mul_four (n := 12) (ZMod.unitOfCoprime 5 (by decide))
  have e : (5 : ZMod 12) * 4 = 8 := by decide
  have e' : circulantGraph ({5, 8} : Set (ZMod 12)) = circulantGraph {5, 4} := by
    ext v w; revert v w; simp only [circulantGraph, fromRel_adj]; decide
  rw [← e']
  simpa [e] using h

end Backbite
