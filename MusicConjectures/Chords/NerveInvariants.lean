module

public import MusicConjectures.Chords.OrbitCover

/-!
# What a nerve isomorphism must preserve: counts of notes shared by chords of the cover

The chords of the orbit cover of `A`, as the nerve sees them, are the blocks `x - A`. A nerve
isomorphism of two chords of the same size relabels the degrees so that the blocks of one cover
become the blocks of the other (`OrbitCover.blocks_of_nerveIso`). So every quantity read off the
family of blocks that does not depend on the names of the degrees is the same for both chords.

* `blocks` : the family of blocks of a chord.
* `NerveIso.blocks_image` : a nerve isomorphism carries the blocks onto the blocks.
* `NerveIso.card_blocks_eq` : so both covers have the same number of different chords.
* `share` : the number of degrees that two chords of a cover share. Over the transpositions, this is
  the interval content of the chord, read without the names of the intervals.

Used towards the theorem of H. Koike and I. Kovács for four notes ("Isomorphic tetravalent cyclic
Haar graphs", Ars Math. Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ} [NeZero n]

/-- The blocks of the orbit cover of `A`: the sets `x - A`. -/
def blocks (A : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  univ.image fun x => A.image (x - ·)

/-- A nerve isomorphism of two chords of the same size carries the blocks of one cover onto the
blocks of the other. -/
theorem NerveIso.blocks_image {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (e : Equiv.Perm (ZMod n))
    (h : ∀ s : Finset (ZMod n), IsFace A s ↔ IsFace B (s.map e.toEmbedding)) :
    (blocks A).image (fun s => s.map e.toEmbedding) = blocks B := by
  ext t
  simp only [blocks, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨s, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := blocks_of_nerveIso hAB e h x
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := blocks_of_nerveIso_symm hAB e h y
    exact ⟨_, ⟨x, rfl⟩, hx⟩

/-- The number of degrees shared by the chords `x` and `y` of the cover of `A`. -/
def share (A : Finset (ZMod n)) (x y : ZMod n) : ℕ :=
  (A.image (x - ·) ∩ A.image (y - ·)).card

omit [NeZero n] in
/-- Transposing two chords of the cover together does not change what they share. -/
theorem share_add (A : Finset (ZMod n)) (x y t : ZMod n) :
    share A (x + t) (y + t) = share A x y := by
  unfold share
  have h : ∀ z : ZMod n, A.image (z + t - ·) = (A.image (z - ·)).image (· + t) := by
    intro z
    rw [image_image]
    refine image_congr fun a _ => ?_
    simp only [Function.comp]; ring
  rw [h x, h y, ← image_inter _ _ (add_left_injective t),
    card_image_of_injective _ (add_left_injective t)]

/-- Two chords with isomorphic nerves have covers with the same number of different chords. -/
theorem NerveIso.card_blocks_eq {A B : Finset (ZMod n)} (hAB : A.card = B.card)
    (h : NerveIso A B) : (blocks A).card = (blocks B).card := by
  obtain ⟨e, he⟩ := h
  rw [← NerveIso.blocks_image hAB e he, card_image_of_injective _ (map_injective _)]

end OrbitCover
