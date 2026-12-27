module

public import MusicConjectures.Paths.BackbiteOneThreeData
public import MusicConjectures.Paths.BackbiteTreeRing

/-!
# Steps 1 and 3, on any number of notes

**On a ring of `n` notes where a note moves by 1 or by 3, backbites link all rows, for every `n`**
(`backbiteLinked_one_three`); so do they for the steps `u` and `3 u` when the step `u` reaches every
note (`backbiteLinked_mul_three`). On 12 notes, `u = 5`: the rows by fourths and minor thirds
(`backbiteLinked_fourths_minorThirds`).

A backbite and the question come from A. Kazazi, *Connectivity of the reconfiguration graph of
Hamiltonian paths*, arXiv:2610.05068, p. 1; its Corollary 1.2 has the steps `1` and `2`. The proof
is ours.

The joints of a row are its steps of 3. `BackbiteTree` has the argument, a tree of cases with
induction, and the kernel checks the trees here (`BackbiteOneThreeData`): first the rows that begin
with a step of 3, then those that begin with a step of 1. One tree serves 17 notes or more, on the
integers for 21 or more and read modulo `n` below; from 9 to 16 notes each number has its own. Up to
8 notes each note is joined to at least half of the others, and Ore's condition is enough
(`BackbiteOre`).
-/

@[expose] public section

namespace Backbite

open SimpleGraph Backbite.Tree

namespace OneThree

/-- First step 3: what the machine needs on the integers. -/
def onInt : Par := ⟨80, 0, 33, 50, 40, 1, 3, 3, 1, false, 1, 1⟩

/-- First step 1, the rows that begin with a step of 3 being settled. -/
def onInt' : Par := ⟨80, 0, 33, 50, 40, 1, 3, 1, 3, true, 1, 1⟩

/-- The certificate `ops` passes modulo `n`, for the first step 3. -/
abbrev Passes (n e : ℕ) (ops : List ℕ) : Prop :=
  run (.mod n e 1 3 3 1 false 1 1) ops [root (.mod n e 1 3 3 1 false 1 1)] = true

/-- The same for the first step 1. -/
abbrev Passes' (n e : ℕ) (ops : List ℕ) : Prop :=
  run (.mod n e 1 3 1 3 true 1 1) ops [root (.mod n e 1 3 1 3 true 1 1)] = true

theorem run_a : run onInt a [root onInt] = true := by decide +kernel
theorem run_b : run onInt' b [root onInt'] = true := by decide +kernel

theorem run_a9 : Passes 9 0 a9 := by decide +kernel
theorem run_b9 : Passes' 9 0 b9 := by decide +kernel
theorem run_a10 : Passes 10 0 a := by decide +kernel
theorem run_b10 : Passes' 10 0 b10 := by decide +kernel
theorem run_a11 : Passes 11 4 a := by decide +kernel
theorem run_b11 : Passes' 11 0 b11 := by decide +kernel
theorem run_a12 : Passes 12 8 a := by decide +kernel
theorem run_b12 : Passes' 12 0 b12 := by decide +kernel
theorem run_a13 : Passes 13 12 a := by decide +kernel
theorem run_b13 : Passes' 13 0 b13 := by decide +kernel
theorem run_a14 : Passes 14 2 a := by decide +kernel
theorem run_b14 : Passes' 14 0 b14 := by decide +kernel
theorem run_a15 : Passes 15 5 a := by decide +kernel
theorem run_b15 : Passes' 15 0 b15 := by decide +kernel
theorem run_a16 : Passes 16 8 a := by decide +kernel
theorem run_b16 : Passes' 16 0 b16 := by decide +kernel
theorem run_a17 : Passes 17 11 a := by decide +kernel
theorem run_b17 : Passes' 17 11 b := by decide +kernel
theorem run_a18 : Passes 18 14 a := by decide +kernel
theorem run_b18 : Passes' 18 14 b := by decide +kernel
theorem run_a19 : Passes 19 17 a := by decide +kernel
theorem run_b19 : Passes' 19 17 b := by decide +kernel
theorem run_a20 : Passes 20 0 a := by decide +kernel
theorem run_b20 : Passes' 20 0 b := by decide +kernel

end OneThree

open OneThree in
/-- **Steps 1 and 3, on any number of notes**: backbites link all rows. (For `n = 0` the notes are
the integers, and there is no row.) -/
theorem backbiteLinked_one_three (n : ℕ) :
    BackbiteLinked (circulantGraph ({1, 3} : Set (ZMod n))) := by
  suffices BackbiteLinked (Tree.steps n 1 3) by simpa [Tree.steps] using this
  rcases Nat.lt_or_ge n 9 with h9 | h9
  · obtain rfl | h0 := Nat.eq_zero_or_pos n
    · exact backbiteLinked_zero
    interval_cases n <;> exact backbiteLinked_of_ore _ (by decide)
  have key : ∀ e ops e' ops', Passes n e ops → Passes' n e' ops' →
      BackbiteLinked (Tree.steps n 1 3) := fun _ _ _ _ h h' => by
    have h1 := low_mod h (by omega) (by simp)
    exact backbiteLinked_one (by omega) (by omega) (by omega)
      (low_mod h' (by omega) fun _ => h1) h1
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · interval_cases n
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
  · have h1 : Low n 1 3 3 := low_int (R := 3) run_a (by constructor <;> decide) (by decide)
      (by decide) (by change 20 < n; omega) (by simp [onInt])
    exact backbiteLinked_one (by omega) (by omega) (by omega)
      (low_int (R := 3) run_b (by constructor <;> decide) (by decide) (by decide)
        (by change 20 < n; omega) fun _ => h1) h1

/-- **Steps `u` and `3 u`**, when `u` is coprime to the number of notes. -/
theorem backbiteLinked_mul_three {n : ℕ} (u : (ZMod n)ˣ) :
    BackbiteLinked (circulantGraph ({u.val, u.val * 3} : Set (ZMod n))) := by
  simpa using backbiteLinked_mul (q := 3) (by simpa [Tree.steps] using backbiteLinked_one_three n) u

/-- **Fourths and minor thirds**: on the 12 notes, backbites link all rows of steps 5 and 3. -/
theorem backbiteLinked_fourths_minorThirds :
    BackbiteLinked (circulantGraph ({5, 3} : Set (ZMod 12))) := by
  have h := backbiteLinked_mul_three (n := 12) (ZMod.unitOfCoprime 5 (by decide))
  have e : (5 : ZMod 12) * 3 = 3 := by decide
  simpa [e] using h

end Backbite
