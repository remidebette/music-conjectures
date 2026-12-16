module

public import MusicConjectures.Chords.HexRigidity

/-!
# Four-note chords that the nerve determines

`Settled A` says that the nerve of its cover determines the chord `A` of four notes up to an affine
map. A chord whose blocks repeat has a period (`injective_blocks_of_forall`).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- The statement for four notes on `n` degrees: two chords of four notes with isomorphic nerves
are affinely equivalent. It fails when 8 divides `n`. -/
def TetradNerveConverse (n : ℕ) : Prop :=
  ∀ A B : Finset (ZMod n), A.card = 4 → B.card = 4 → NerveIso A B → AffineEquiv A B

/-- The nerve of the cover determines the chord `A` of four notes, up to an affine map. -/
def Settled (A : Finset (ZMod n)) : Prop :=
  ∀ B : Finset (ZMod n), B.card = 4 → NerveIso A B → AffineEquiv A B

/-- **Half twins**: up to affine maps, two chords `{0, h, b, c}` and `{0, h, b, c + h}`, where `h`
is half the note clock and the intervals `c - b` and `c - b + h` close after the same numbers of
steps. On 12 degrees `h` is the tritone: one note has moved by a tritone. -/
def HalfTwins (A B : Finset (ZMod n)) : Prop :=
  ∃ (h : ℕ) (b c : ZMod n), n = 2 * h ∧
    (∀ k : ℕ, (k : ZMod n) * (c - b) = 0 ↔ (k : ZMod n) * (c - b + h) = 0) ∧
    AffineEquiv A {0, (h : ZMod n), b, c} ∧ AffineEquiv B {0, (h : ZMod n), b, c + h}

omit [NeZero n] in
/-- A chord of four notes that no transposition leaves in place has no period. It is enough to
look at the transpositions `t` with `4 * t = 0`. -/
theorem injective_blocks_of_forall {A : Finset (ZMod n)} (hA : A.card = 4)
    (h : ∀ t : ZMod n, 4 * t = 0 → t ≠ 0 → A.image (t + ·) ≠ A) :
    Function.Injective fun x : ZMod n => A.image (x - ·) := by
  intro x y hxy
  have hsum : ∀ z : ZMod n, ∑ w ∈ A.image (z - ·), w = 4 * z - ∑ a ∈ A, a := by
    intro z
    rw [sum_image fun a _ b _ hab => sub_right_injective hab, sum_sub_distrib, sum_const, hA,
      nsmul_eq_mul]
    rfl
  have h' := congrArg (fun s : Finset (ZMod n) => ∑ w ∈ s, w) hxy
  simp only [hsum] at h'
  by_contra hne
  refine h (y - x) (by linear_combination -h') (sub_ne_zero.mpr (Ne.symm hne)) ?_
  have e := congrArg (fun s : Finset (ZMod n) => s.image (y - ·)) hxy
  simp only [image_image] at e
  have e₁ : (y - ·) ∘ (x - ·) = ((y - x) + · : ZMod n → ZMod n) := by
    funext a; simp only [Function.comp]; ring
  have e₂ : (y - ·) ∘ (y - ·) = (id : ZMod n → ZMod n) := by
    funext a; simp only [Function.comp, id]; ring
  rw [e₁, e₂, image_id] at e
  exact e

end OrbitCover
