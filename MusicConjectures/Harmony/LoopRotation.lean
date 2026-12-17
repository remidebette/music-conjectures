module

public import MusicConjectures.Harmony.Progression

/-!
# A loop's resolutions do not depend on where it starts

`Progression.ResolutionsRotationInvariant`: the number of steps of a loop that settle the chord
before them is the same whichever chord the loop is started on (`resolutionsRotationInvariant`).
The pairs of consecutive chords of a rotated loop are the pairs of the loop, rotated
(`cyclicPairs_rotate`).
-/

@[expose] public section

namespace Progression

theorem drop_zip' {α β : Type*} (l : List α) (l' : List β) (m : ℕ) :
    (l.zip l').drop m = (l.drop m).zip (l'.drop m) := by
  induction l generalizing l' m with
  | nil => simp
  | cons a l ih => cases l' <;> cases m <;> simp [ih]

theorem take_zip' {α β : Type*} (l : List α) (l' : List β) (m : ℕ) :
    (l.zip l').take m = (l.take m).zip (l'.take m) := by
  induction l generalizing l' m with
  | nil => simp
  | cons a l ih => cases l' <;> cases m <;> simp [ih]

theorem zip_rotate {α β : Type*} (l : List α) (l' : List β) (h : l.length = l'.length) (n : ℕ) :
    (l.rotate n).zip (l'.rotate n) = (l.zip l').rotate n := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod,
    List.rotate_eq_drop_append_take_mod, List.zip_append (by simp [h]), List.length_zip, h,
    Nat.min_self, drop_zip', take_zip']

theorem cyclicPairs_rotate (l : List Chord) (n : ℕ) :
    cyclicPairs (l.rotate n) = (cyclicPairs l).rotate n := by
  unfold cyclicPairs ProgressionClock.cyclicPairs
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, zip_rotate _ _ (by simp)]

/-- **The resolutions of a loop do not depend on where it starts.** -/
theorem resolutionsRotationInvariant : ResolutionsRotationInvariant := by
  intro pop k l n
  simp only [resolutions, cyclicPairs_rotate]
  exact ((cyclicPairs l).rotate_perm n).countP_eq _

end Progression
