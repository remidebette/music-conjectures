module

public import MusicConjectures.Chords.BCITwicePrime
public import CFSG.Permutation.BurnsideSchur.Main

/-!
# Chords whose blocks are kept by a primitive group

The *blocks* of a chord `A` on `ZMod n` are the sets `x - A`; the bijections of the notes that
carry blocks to blocks form a group `G` (`keepGroup (blocks A)`), which holds the translations.

**If `G` moves any two distinct notes to any two distinct notes, the chord is a difference set**
(`exists_diffCount_eq_of_two_pretransitive`): every nonzero interval `d` occurs the same number of
times as a difference of two notes of the chord (`diffCount A d`). Indeed the blocks through two
notes go to the blocks through their images, so their number does not depend on the pair, and the
number of transpositions `z` with `x, y ∈ z - A` is that number times the multiplicity of a
block, which is the number of periods of the chord.

**If `G` is primitive and `n` is not prime, the chord is a difference set**
(`exists_diffCount_eq_of_isPreprimitive`): by the Burnside–Schur theorem (H. Wielandt, *Finite
Permutation Groups*, Academic Press, 1964, Theorem 25.3, p. 65), a primitive group holding a
regular cyclic group of composite degree is 2-transitive. We use it as formalised by Axiom Math
(`CFSG.burnside_schur`, copied unchanged into `CFSG/`).

This is the primitive case of Pálfy's proof (P. P. Pálfy, "Isomorphism problem for relational
structures with a cyclic automorphism", European J. Combin. 8 (1987), 35–43, p. 37) seen through
the web of a chord: what remains there is the case of difference sets, whose 2-transitive groups
are listed by W. M. Kantor ("Classification of 2-transitive symmetric designs", Graphs Combin. 1
(1985), 165–166), a list that rests on the classification of finite simple groups.
-/

@[expose] public section

open Finset

namespace OrbitCover.TwicePrime

variable {n : ℕ} [NeZero n]

/-- The number of times `d` occurs as a difference `a - a'` of two notes of a chord. -/
def diffCount (A : Finset (ZMod n)) (d : ZMod n) : ℕ := (A.filter fun a => a - d ∈ A).card

/-- The blocks of a chord through two notes. -/
def blocksThru (A : Finset (ZMod n)) (x y : ZMod n) : Finset (Finset (ZMod n)) :=
  (blocks A).filter fun s => x ∈ s ∧ y ∈ s

/-- A bijection keeping the blocks carries the blocks through two notes onto those through their
images. -/
theorem card_blocksThru_eq {A : Finset (ZMod n)} {g : Equiv.Perm (ZMod n)}
    (hg : g ∈ keepGroup (blocks A)) (x y : ZMod n) :
    (blocksThru A x y).card = (blocksThru A (g x) (g y)).card := by
  have hS : permImg g (blocks A) = blocks A := hg
  have himg : (blocksThru A x y).image (act g) = blocksThru A (g x) (g y) := by
    ext t
    simp only [blocksThru, mem_image, mem_filter]
    constructor
    · rintro ⟨s, ⟨hs, hx, hy⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← hS]; exact mem_image_of_mem _ hs
      · rw [mem_act, Equiv.symm_apply_apply]; exact hx
      · rw [mem_act, Equiv.symm_apply_apply]; exact hy
    · rintro ⟨ht, hx, hy⟩
      rw [← hS] at ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      exact ⟨s, ⟨hs, (mem_map' g.toEmbedding).mp hx, (mem_map' g.toEmbedding).mp hy⟩, rfl⟩
  rw [← himg, card_image_of_injective _ (fun s t h => by simpa [act] using h)]

/-- The number of transpositions `z` whose block `z - A` holds `x` and `y` is the number of times
`y - x` occurs as a difference. -/
theorem card_filter_mem_blk (A : Finset (ZMod n)) (x y : ZMod n) :
    (univ.filter fun z => x ∈ blk A z ∧ y ∈ blk A z).card = diffCount A (y - x) := by
  rw [diffCount]
  refine card_bij (fun z _ => z - x) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_blk] at hz ⊢
    refine ⟨hz.1, ?_⟩
    convert hz.2 using 1; ring
  · intro z _ z' _ h; simpa using h
  · intro a ha
    simp only [mem_filter] at ha
    refine ⟨a + x, ?_, by ring⟩
    simp only [mem_filter, mem_univ, true_and, mem_blk]
    refine ⟨by simpa using ha.1, ?_⟩
    convert ha.2 using 1; ring

/-- Every block is `z - A` for as many `z` as there are for the block `0 - A`. -/
theorem card_filter_blk_eq (A : Finset (ZMod n)) (z₀ : ZMod n) :
    (univ.filter fun z => blk A z = blk A z₀).card =
      (univ.filter fun w => blk A w = blk A 0).card := by
  have hshift : ∀ w c : ZMod n, blk A (w + c) = act (Equiv.addRight c) (blk A w) := fun w c =>
    (act_addRight_blk A c w).symm
  have hinj : Function.Injective (act (Equiv.addRight (-z₀))) := fun s t h => by
    simpa [act] using h
  refine card_bij (fun z _ => z - z₀) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [sub_eq_add_neg, hshift, hz, ← hshift, add_neg_cancel]
  · intro z _ z' _ h; simpa using h
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨w + z₀, ?_, by ring⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [hshift, hw, ← hshift, zero_add]

/-- The differences count blocks: `diffCount A (y - x)` is the number of blocks through `x` and
`y` times the multiplicity of a block. -/
theorem diffCount_eq (A : Finset (ZMod n)) (x y : ZMod n) :
    diffCount A (y - x) =
      (blocksThru A x y).card * (univ.filter fun w => blk A w = blk A 0).card := by
  rw [← card_filter_mem_blk]
  rw [card_eq_sum_card_fiberwise (f := blk A) (t := blocksThru A x y)]
  · rw [sum_const_nat]
    intro s hs
    simp only [blocksThru, mem_filter, blocks, mem_image, mem_univ, true_and] at hs
    obtain ⟨⟨z₀, rfl⟩, hx, hy⟩ := hs
    rw [← card_filter_blk_eq A z₀]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨⟨h ▸ hx, h ▸ hy⟩, h⟩
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp only [blocksThru, coe_filter, Set.mem_ofPred_eq, blocks, mem_image, mem_univ, true_and]
    exact ⟨⟨z, rfl⟩, hz⟩

/-- **A chord whose block-keeping group is 2-transitive is a difference set**: every nonzero
interval occurs equally often as a difference of two of its notes. -/
theorem exists_diffCount_eq_of_two_pretransitive {A : Finset (ZMod n)}
    (h2 : MulAction.IsMultiplyPretransitive (keepGroup (blocks A)) (ZMod n) 2) :
    ∃ l, ∀ d : ZMod n, d ≠ 0 → diffCount A d = l := by
  rw [MulAction.is_two_pretransitive_iff] at h2
  by_cases hn : ∃ d₀ : ZMod n, d₀ ≠ 0
  · obtain ⟨d₀, hd₀⟩ := hn
    refine ⟨diffCount A d₀, fun d hd => ?_⟩
    obtain ⟨g, hg0, hgd⟩ := h2 (a := 0) (b := d) (c := 0) (d := d₀) hd.symm hd₀.symm
    have h1 := diffCount_eq A 0 d
    have h2' := diffCount_eq A 0 d₀
    rw [sub_zero] at h1 h2'
    rw [h1, h2', card_blocksThru_eq g.2 0 d]
    have e0 : (g : Equiv.Perm (ZMod n)) 0 = 0 := hg0
    have ed : (g : Equiv.Perm (ZMod n)) d = d₀ := hgd
    rw [e0, ed]
  · push Not at hn
    exact ⟨0, fun d hd => absurd (hn d) hd⟩

/-- **A chord on a composite number of notes whose block-keeping group is primitive is a
difference set.** -/
theorem exists_diffCount_eq_of_isPreprimitive {A : Finset (ZMod n)} (hn : ¬ n.Prime)
    (hn2 : 2 ≤ n) [MulAction.IsPreprimitive (keepGroup (blocks A)) (ZMod n)] :
    ∃ l, ∀ d : ZMod n, d ≠ 0 → diffCount A d = l := by
  set G := keepGroup (blocks A)
  set K := Subgroup.zpowers (Equiv.addRight (1 : ZMod n))
  have hmem : ∀ k ∈ K, ∃ c : ZMod n, k = Equiv.addRight c := by
    intro k hk
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    exact ⟨_, Equiv.zsmul_addRight 1 j⟩
  have hKG : K ≤ G := (Subgroup.zpowers_le).mpr (blocks_image_add A 1)
  have : MulAction.IsPretransitive K (ZMod n) := ⟨fun x y => by
    refine ⟨⟨(Equiv.addRight (1 : ZMod n)) ^ ((y - x).val : ℤ), Subgroup.zpow_mem_zpowers _ _⟩, ?_⟩
    change ((Equiv.addRight (1 : ZMod n)) ^ ((y - x).val : ℤ)) x = y
    rw [Equiv.zsmul_addRight, Equiv.coe_addRight, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    show x + (y - x) = y
    ring⟩
  have hK : ∀ x : ZMod n, MulAction.stabilizer K x = ⊥ := by
    intro x
    refine (Subgroup.eq_bot_iff_forall _).mpr fun k hk => ?_
    obtain ⟨c, hc⟩ := hmem k k.2
    rw [MulAction.mem_stabilizer_iff] at hk
    have hx : (k : Equiv.Perm (ZMod n)) x = x := hk
    rw [hc, Equiv.coe_addRight, add_eq_left] at hx
    exact Subtype.ext (by rw [hc, hx]; ext z; simp)
  rcases CFSG.burnside_schur G K (by rw [Nat.card_zmod]; exact hn2) hKG hK with
    h2 | ⟨p, hp, hcard, -⟩
  · exact exists_diffCount_eq_of_two_pretransitive h2
  · rw [Nat.card_zmod] at hcard
    exact absurd (hcard ▸ hp) hn

end OrbitCover.TwicePrime
