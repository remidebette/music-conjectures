module

public import MusicConjectures.Chords.BCISlides

/-!
# Slides of a whole class, and renamings affine on each class

`nerveIso_slide` (`BCISlides`) moves one note of a chord `H ∪ {1, 1 + j}` inside its class
modulo `d`, with `H` a subgroup. The same renaming works for any number of notes in one class, and
for any `H` that only needs to be periodic:

**A slide keeps the web** (`nerveIso_slide_class`). Let `d ∣ n`, `u` a unit, `H` a chord that
does not change when moved by `(1 - u) c` for any multiple `c` of `d`, and `E` a chord whose notes
all lie in one class modulo `d`. Then `H ∪ E` and `H ∪ slideMap u E` have the same web: each note
`r + d k` of `E` (`r` its residue) moves to `r + u d k`.

The notes are renamed by `slideMap u`, and the transposition `x` by
`slideMap u (x - b) + slideMap u b`, `b` a note of the class of `E`.

`scripts/bci_web_moves.js` asks whether these slides, with affine maps and complements, account
for every pair of chords with one web on the note clocks up to 27 that are not BCI. They do on 8,
18, 25 and 27; on 16 all but one pair, `{0, 1, 2, 5, 8, 10}` and `{0, 2, 3, 7, 8, 10}`, and on 24
all but nine (`notes/problems/bci-note-clocks.md`). For those ten pairs the renaming is affine on
each class modulo 2 or 4, on the notes and on the transpositions, with multipliers that change
from class to class: `nerveIso_classAffine` gives the condition for such a renaming to keep the
web, for every `n`.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n d : ℕ} [NeZero d] (hd : d ∣ n)

/-- The transpositions of a slide, in terms of the notes: `x ↦ slideMap u (x - b) + slideMap u b`
sends the block `x - (H ∪ E)` to the block of the slid chord. -/
theorem slide_class_blocks (U : (ZMod n)ˣ) {H E : Finset (ZMod n)} {b : ZMod n}
    (hH : ∀ c, ZMod.castHom hd (ZMod d) c = 0 → ∀ a ∈ H, a + (1 - (U : ZMod n)) * c ∈ H)
    (hE : ∀ e ∈ E, ZMod.castHom hd (ZMod d) (e - b) = 0) (x : ZMod n) :
    ((H ∪ E).image (x - ·)).map (slidePerm hd U).toEmbedding =
      (H ∪ E.image (slideMap hd U)).image
        ((slideMap hd U (x - b) + slideMap hd U b) - ·) := by
  set u : ZMod n := (U : ZMod n)
  set y := slideMap hd u (x - b) + slideMap hd u b
  have hE' : (E.image (x - ·)).map (slidePerm hd U).toEmbedding =
      (E.image (slideMap hd u)).image (y - ·) := by
    rw [map_eq_image, image_image, image_image]
    refine image_congr fun e he => ?_
    have h1 : ZMod.castHom hd (ZMod d) (b - e) = 0 := by
      rw [← neg_sub, map_neg, hE e he, neg_zero]
    have h2 := hE e he
    simp only [Function.comp_apply, Equiv.coe_toEmbedding, slidePerm_apply]
    rw [show x - e = (x - b) + (b - e) by ring, slideMap_add hd _ _ _ h1,
      show e = b + (e - b) by ring, slideMap_add hd _ _ _ h2]
    simp only [y]; ring
  have hH' : (H.image (x - ·)).map (slidePerm hd U).toEmbedding = H.image (y - ·) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      simp only [mem_map, mem_image, Equiv.coe_toEmbedding, slidePerm_apply] at hz
      obtain ⟨_, ⟨h, hh, rfl⟩, rfl⟩ := hz
      set c := slideRes hd (x - b) + slideRes hd b - slideRes hd (x - h) - h
      have hc : ZMod.castHom hd (ZMod d) c = 0 := by
        simp only [c, map_sub, map_add, castHom_slideRes]; ring
      refine mem_image.mpr ⟨h + (1 - u) * c, hH c hc h hh, ?_⟩
      simp only [y, c, slideMap]; ring
    · rw [card_map, card_image_of_injective _ (sub_right_injective),
        card_image_of_injective _ (sub_right_injective)]
  rw [image_union, map_union, image_union, hE', hH']

/-- **A slide of one class keeps the web.** -/
theorem nerveIso_slide_class (U : (ZMod n)ˣ) {H E : Finset (ZMod n)} {b : ZMod n}
    (hH : ∀ c, ZMod.castHom hd (ZMod d) c = 0 → ∀ a ∈ H, a + (1 - (U : ZMod n)) * c ∈ H)
    (hE : ∀ e ∈ E, ZMod.castHom hd (ZMod d) (e - b) = 0) :
    NerveIso (H ∪ E) (H ∪ E.image (slideMap hd U)) := by
  refine nerveIso_of_blocks (slidePerm hd U) (fun x => ⟨_, slide_class_blocks hd U hH hE x⟩)
    fun y => ⟨(slidePerm hd U).symm (y - slideMap hd U b) + b, ?_⟩
  rw [slide_class_blocks hd U hH hE, add_sub_cancel_right]
  congr 2
  rw [← slidePerm_apply, Equiv.apply_symm_apply, sub_add_cancel]

/-- **A renaming that sends every block into a block.** If a bijection `α` of the notes sends each
note `x - a` of the block of `x` to a note of the block `β x - B`, and `B` has no more notes than
`A`, then `A` and `B` have the same web. -/
theorem nerveIso_of_mem {A B : Finset (ZMod n)} (hcard : B.card ≤ A.card)
    (α β : Equiv.Perm (ZMod n)) (h : ∀ x, ∀ a ∈ A, β x - α (x - a) ∈ B) : NerveIso A B := by
  have blk : ∀ x, (A.image (x - ·)).map α.toEmbedding = B.image (β x - ·) := by
    intro x
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [mem_map, mem_image, Equiv.coe_toEmbedding] at hy
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hy
      exact mem_image.mpr ⟨_, h x a ha, sub_sub_cancel _ _⟩
    · rw [card_map, card_image_of_injective _ sub_right_injective,
        card_image_of_injective _ sub_right_injective]
      exact hcard
  exact nerveIso_of_blocks α (fun x => ⟨β x, blk x⟩)
    fun y => ⟨β.symm y, by rw [blk, Equiv.apply_symm_apply]⟩

omit [NeZero d] in
/-- **Renamings affine on each class.** Rename the notes by `y ↦ u y + p` and the transpositions
by `x ↦ w x + q`, the coefficients depending on the class of `y` or `x` modulo `d`. The renaming
sends the web of `A` to that of `B` when every note of every block lands in the image block
(`nerveIso_of_mem`); written out, for a transposition `x` of class `c` and a note `a` of the
chord, with `c'` the class of `x - a`:
`(w c - u c') x + u c' a + q c - p c' ∈ B`. When `w c = u c'` the condition does not depend on
`x`; otherwise it asks `B` to repeat under `(w c - u c') d`. Slides (`slideMap`), affine maps and
the renamings found by `scripts/bci_web_moves.js` for the pairs slides leave are of this kind. -/
theorem nerveIso_classAffine {A B : Finset (ZMod n)} (hcard : B.card ≤ A.card)
    (α β : Equiv.Perm (ZMod n)) (u p w q : ZMod d → ZMod n)
    (hα : ∀ y, α y = u (ZMod.castHom hd (ZMod d) y) * y + p (ZMod.castHom hd (ZMod d) y))
    (hβ : ∀ x, β x = w (ZMod.castHom hd (ZMod d) x) * x + q (ZMod.castHom hd (ZMod d) x))
    (h : ∀ x, ∀ a ∈ A,
      (w (ZMod.castHom hd (ZMod d) x) - u (ZMod.castHom hd (ZMod d) (x - a))) * x
        + u (ZMod.castHom hd (ZMod d) (x - a)) * a + q (ZMod.castHom hd (ZMod d) x)
        - p (ZMod.castHom hd (ZMod d) (x - a)) ∈ B) :
    NerveIso A B :=
  nerveIso_of_mem hcard α β fun x a ha => by
    convert h x a ha using 1
    rw [hα, hβ]; ring

end OrbitCover
