module

public import MusicConjectures.Chords.BCICompute
public import KnownResults.GroupTheory.SpecificGroups.ZModCayleyPrime

/-!
# A note clock with a prime number of notes is BCI

**On a prime number of notes, two chords with isomorphic shared-note webs are affine images of each
other** (`isBCI_prime`). The blocks of a chord (`blocks`, the translates of `-A`) form a family of
sets that every transposition keeps (`blocks_image_add`), and a nerve isomorphism carries the
blocks of one chord onto those of the other (`NerveIso.blocks_image`). On a prime number of points
such a bijection can be replaced by an affine one (`ZMod.exists_affine_of_perm_map_eq`, Babai's
argument through Sylow subgroups, in `KnownResults`), which carries the chord itself.

This is known: A. Sattari, M. Arezoomand and M. A. Iranmanesh, "On BCI-groups and CI-groups",
arXiv:2003.06624, 2020, Theorem 4, p. 5, citing M. Arezoomand and B. Taeri; and it follows from
P. P. Pálfy, "Isomorphism problem for relational structures with a cyclic automorphism", European
J. Combin. 8 (1987), 35–43. It stays here, beside `IsBCI`, because it is stated on our own
definitions; the general step it uses is the known result in `KnownResults`.
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {p : ℕ} [Fact p.Prime]

/-- **A note clock with a prime number of notes is BCI.** -/
theorem isBCI_prime : IsBCI p := by
  intro A B hAB h
  obtain ⟨e, he⟩ := h
  have hS := NerveIso.blocks_image hAB e he
  obtain ⟨u, b, hu, himg⟩ := ZMod.exists_affine_of_perm_map_eq (blocks A) (blocks B)
    (blocks_image_add A) (blocks_image_add B) e hS
  have hmem : B.image (fun x => 0 - x) ∈ blocks B := mem_image.mpr ⟨0, mem_univ _, rfl⟩
  rw [← himg] at hmem
  obtain ⟨s, hs, hse⟩ := mem_image.mp hmem
  obtain ⟨y, -, rfl⟩ := mem_image.mp hs
  have hB : B = (B.image fun x => 0 - x).image fun x => 0 - x := by
    rw [image_image]; simp
  refine ⟨u, u⁻¹, -(u * y + b), mul_inv_cancel₀ hu, ?_⟩
  rw [hB, ← hse, image_image, image_image]
  refine image_congr fun a _ => ?_
  simp only [Function.comp_apply]
  ring

end OrbitCover
