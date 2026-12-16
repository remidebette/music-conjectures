module

public import MusicConjectures.Chords.OrbitCover

/-!
# The 21 types of four-note chords on 12 notes

On 12 notes the chords of four notes fall into exactly 21 classes under the maps `x ↦ u x + t` with
`u` among 1, 5, 7, 11: transposition, inversion (11) and the multiplications by 5 and 7.

* `tetradReps` : one chord in each class.
* `tetrad_cover` : every chord of four notes is an affine image of one of them.
* `tetradReps_pairwise` : no two of them are affinely equivalent.

By the theorem of H. Koike and I. Kovács ("Isomorphic tetravalent cyclic Haar graphs", Ars Math.
Contemp. 7 (2014), 215–235, arXiv:1212.3208, Theorem 1.1, p. 2), proved on 12 notes as
`tetradNerveConverse_twelve` (`TetradTo26`), these are also the chord types that the nerve of the
orbit cover tells apart. What the nerve keeps of a chord is which of its transpositions share notes,
without the names of the notes; this is enough to recover the chord type.
-/

@[expose] public section

open Finset

namespace OrbitCover

/-- One chord of four notes in each affine class on 12 notes. -/
def tetradReps : List (Finset (ZMod 12)) :=
  [{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 3, 4},
   {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 3, 7}, {0, 1, 3, 9}, {0, 1, 3, 10}, {0, 1, 4, 5},
   {0, 1, 4, 7}, {0, 1, 4, 8}, {0, 1, 4, 9}, {0, 1, 5, 6}, {0, 2, 4, 6}, {0, 2, 4, 8},
   {0, 1, 6, 7}, {0, 2, 6, 8}, {0, 3, 6, 9}]

/-- Every chord of four notes that contains `0` is an affine image of one of the 21. -/
theorem tetrad_cover_zero : ∀ a b c : ZMod 12, ({0, a, b, c} : Finset (ZMod 12)).card = 4 →
    ∃ u ∈ ({1, 5, 7, 11} : Finset (ZMod 12)), ∃ t : ZMod 12,
      ({0, a, b, c} : Finset (ZMod 12)).image (fun x => u * x + t) ∈ tetradReps := by
  decide +kernel

/-- Every chord of four notes on 12 notes is an affine image of one of the 21. -/
theorem tetrad_cover (A : Finset (ZMod 12)) (hA : A.card = 4) :
    ∃ u ∈ ({1, 5, 7, 11} : Finset (ZMod 12)), ∃ t : ZMod 12,
      A.image (fun x => u * x + t) ∈ tetradReps := by
  obtain ⟨p, hp⟩ := card_pos.mp (by rw [hA]; norm_num : 0 < A.card)
  have hinj : Function.Injective fun x : ZMod 12 => x - p := sub_left_injective
  have h0 : (0 : ZMod 12) ∈ A.image (· - p) := mem_image.mpr ⟨p, hp, sub_self p⟩
  have hc : ((A.image (· - p)).erase 0).card = 3 := by
    rw [card_erase_of_mem h0, card_image_of_injective _ hinj, hA]
  obtain ⟨a, b, c, -, -, -, habc⟩ := card_eq_three.mp hc
  have hA' : A.image (· - p) = {0, a, b, c} := by
    rw [← habc, insert_erase h0]
  obtain ⟨u, hu, t, hR⟩ := tetrad_cover_zero a b c (by
    rw [← hA', card_image_of_injective _ hinj, hA])
  refine ⟨u, hu, t - u * p, ?_⟩
  rw [← hA', image_image] at hR
  have : (fun x : ZMod 12 => u * x + (t - u * p)) = (fun x => u * x + t) ∘ fun x => x - p := by
    funext x; simp only [Function.comp]; ring
  rw [this]; exact hR

/-- No two of the 21 chords are affinely equivalent. -/
theorem tetradReps_pairwise : tetradReps.Pairwise fun A B => ¬ AffineEquiv A B := by
  decide +kernel

end OrbitCover
