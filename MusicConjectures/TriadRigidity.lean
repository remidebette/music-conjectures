import MusicConjectures.OrbitCoverLibrary

/-!
# Towards the triad theorem by the rigidity of the Tonnetz

The nerve of the cover of a triad `{0, a, b}` is a Tonnetz wound on a torus: the chord of index
`x` shares a degree with the chords of indices `x ± a`, `x ± b`, `x ± (b - a)`, six neighbours
placed around `x` like the six neighbours of a point of the triangular lattice, and the triples
of chords with a common degree are half of its triangles. For a triad in general position this
picture is faithful near every point, and an isomorphism of nerves has to respect it; it then
moves by a constant step along each of the two directions `a` and `b`, which makes it affine.

This is a route to the theorem of D. Wiedemann and M. E. Zieve ("Equivalence of sparse
circulants: the bipartite Ádám problem", arXiv:0706.1567, Theorem 1.1, p. 2: two triads with
isomorphic nerves are affinely equivalent) that does not go through sums of roots of unity. It is
a plan, not a proof: this file holds its definitions and the steps proved so far.

* `directions`, `IsGenericTriad` : the six directions around a chord, in the order of the
  hexagon, and the condition that the picture is faithful (the six are different and two of them
  differ by a direction only when they are next to each other on the hexagon).
* `NerveIso.sub_mem_iff` : an isomorphism of nerves sends chords with a common degree to chords
  with a common degree.
* `affineEquiv_of_nerveIso_steps` : **the last step.** An isomorphism of nerves that moves by a
  constant step along two directions which together reach every index is affine.
* `isGenericTriad_thirteen` : on 13 degrees the triad `{0, 1, 4}` is in general position, and it
  is the least number of degrees with such a triad.

Missing: that an isomorphism from a triad in general position does move by constant steps (the
hexagon around each chord is carried to a hexagon, and the correspondence of directions cannot
change from a chord to its neighbour), and the triads that are not in general position, which
form a few families (`notes/problems/orbit-covers.md`).
-/

open Finset

namespace OrbitCover

variable {n : ℕ}

/-- The six directions around a chord of the cover of `{0, a, b}`, in the order of the hexagon:
each is next to the one before and the one after, and opposite the one three places on. -/
def directions (a b : ZMod n) : List (ZMod n) := [a, b, b - a, -a, -b, a - b]

/-- The triad `{0, a, b}` is in general position: its six directions are different and not zero,
and two of them differ by a direction exactly when they are next to each other on the hexagon. -/
def IsGenericTriad (a b : ZMod n) : Prop :=
  (directions a b).Nodup ∧ (0 : ZMod n) ∉ directions a b ∧
    ∀ i : Fin 6, ∀ j : Fin 6, i ≠ j →
      (((directions a b)[i.val]! - (directions a b)[j.val]! ∈ directions a b) ↔
        (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val)

instance (a b : ZMod n) : Decidable (IsGenericTriad a b) := by
  unfold IsGenericTriad; infer_instance

/-- An isomorphism of nerves sends two chords with a common degree to two chords with a common
degree: the difference of their indices is an interval of the chord on both sides. -/
theorem NerveIso.sub_mem_iff {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) (x y : ZMod n) :
    (∃ a ∈ A, ∃ a' ∈ A, a - a' = y - x) ↔ ∃ b ∈ B, ∃ b' ∈ B, b - b' = e y - e x := by
  rw [← isFace_pair_iff, ← isFace_pair_iff, h]
  have : ({x, y} : Finset (ZMod n)).map e.toEmbedding = {e x, e y} := by
    ext z; simp
  rw [this]

variable [NeZero n]

/-- **The last step of the plan.** If an isomorphism of nerves moves by a constant step `a'`
along `a` and by a constant step `b'` along `b`, and `a` and `b` together reach every index
(`1` is a combination of them), then an affine map with invertible slope sends `A` onto `B`. -/
theorem affineEquiv_of_nerveIso_steps {A B : Finset (ZMod n)} (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding))
    (a b a' b' : ZMod n) (ha : ∀ x, e (x + a) = e x + a') (hb : ∀ x, e (x + b) = e x + b')
    (i j : ℕ) (hgen : (i : ZMod n) * a + (j : ZMod n) * b = 1) : AffineEquiv A B := by
  have hka : ∀ (k : ℕ) (x : ZMod n), e (x + (k : ZMod n) * a) = e x + (k : ZMod n) * a' := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have e1 : x + ((k + 1 : ℕ) : ZMod n) * a = (x + (k : ZMod n) * a) + a := by push_cast; ring
      rw [e1, ha, ih]; push_cast; ring
  have hkb : ∀ (k : ℕ) (x : ZMod n), e (x + (k : ZMod n) * b) = e x + (k : ZMod n) * b' := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have e1 : x + ((k + 1 : ℕ) : ZMod n) * b = (x + (k : ZMod n) * b) + b := by push_cast; ring
      rw [e1, hb, ih]; push_cast; ring
  refine affineEquiv_of_nerveIso_step e h ((i : ZMod n) * a' + (j : ZMod n) * b') fun x => ?_
  have e1 : x + 1 = (x + (i : ZMod n) * a) + (j : ZMod n) * b := by rw [← hgen]; ring
  rw [e1, hkb, hka]; ring

/-- On 13 degrees the triad `{0, 1, 4}` is in general position, and no triad is on fewer than 13
degrees (checked here from 7 to 12). -/
theorem isGenericTriad_thirteen : IsGenericTriad (1 : ZMod 13) 4 ∧
    (∀ a b : ZMod 7, ¬ IsGenericTriad a b) ∧ (∀ a b : ZMod 8, ¬ IsGenericTriad a b) ∧
    (∀ a b : ZMod 9, ¬ IsGenericTriad a b) ∧ (∀ a b : ZMod 10, ¬ IsGenericTriad a b) ∧
    (∀ a b : ZMod 11, ¬ IsGenericTriad a b) ∧ (∀ a b : ZMod 12, ¬ IsGenericTriad a b) := by
  decide +kernel

end OrbitCover
