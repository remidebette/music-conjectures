module

public import MusicConjectures.Chords.BCIPrimeProductSpecial

/-!
# A note clock of `q p` notes, `q < p` primes, is BCI

A chord's *web* (its nerve) records which notes its blocks `x - A` share. The note clock of `n`
notes is *BCI* when two chords of one size with isomorphic webs are always affine images of each
other (`IsBCI`, in `BCINoteClocks.lean`). This file proves it for `n = q p`, `q < p` primes: 15,
21, 33, 35, 39, 51, ... (twice a prime is `isBCI_twicePrime`).

Let `G` be the group of bijections keeping the blocks of `A`, and `e` a bijection carrying them
onto those of `B`.

* If `p²` does not divide `|G|`, Sylow's theorem twice and Bézout give an affine bijection
  carrying the blocks onto each other (`exists_affine_of_not_sq_dvd`), hence `A` onto `B`.
* If `p²` divides `|G|`, a skew fiber translation keeps the blocks of `A` (`exists_skew_of_sq_dvd`),
  so `A` splits at most one class modulo `q` (`isSplit_eq`); the same holds for `B`, whose group
  is conjugate to `G`. Such chords are settled by `affineEquiv_of_cols`.

Our own argument, built on Babai's reduction (L. Babai, "Isomorphism problem for a class of
point-symmetric structures", Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1). For
chords whose differences are all distinct (configurations), every cyclic group is BCI:
K. Koike, I. Kovács, D. Marušič, M. Muzychuk, "Cyclic groups are CI-groups for balanced
configurations", Des. Codes Cryptogr. 87 (2019), 1227–1235, arXiv:1511.07285, the main theorem
(stated in the abstract, p. 1227). For odd `q p` the theorem is known by another road: the web is
a Cayley graph of the dihedral group of order `2 q p` on its reflections, and that group is DCI
(J. Morris, "Dihedral groups of order 2pq or 2pqr are DCI", arXiv:2311.12277, 2023, Theorem 1.2,
p. 2).
-/

@[expose] public section

open Finset

namespace OrbitCover.PrimeProduct

open TwicePrime

variable {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]

/-- Conjugate families have block-keeping groups of one order. -/
theorem card_keepGroup_eq {α : Type*} [DecidableEq α] {S S' : Finset (Finset α)}
    (e : Equiv.Perm α) (he : permImg e S = S') :
    Nat.card (keepGroup S) = Nat.card (keepGroup S') := by
  have heS : permImg e⁻¹ S' = S := by rw [← he, ← permImg_mul, inv_mul_cancel, permImg_one]
  refine Nat.card_congr
    { toFun := fun g => ⟨e * g.1 * e⁻¹, by
        rw [mem_keepGroup, permImg_mul, permImg_mul, heS, mem_keepGroup.mp g.2, he]⟩
      invFun := fun g => ⟨e⁻¹ * g.1 * e, by
        rw [mem_keepGroup, permImg_mul, permImg_mul, he, mem_keepGroup.mp g.2, heS]⟩
      left_inv := fun g => Subtype.ext (by simp only; group)
      right_inv := fun g => Subtype.ext (by simp only; group) }

omit hp in
/-- With at most one split class, every class but one lies inside the chord or outside it. -/
theorem exists_full {A : Finset (ZMod (q * p))} (hA : ∀ i i', IsSplit A i → IsSplit A i' → i = i') :
    ∃ i₀, ∀ a ∈ A, red a ≠ i₀ → ∀ b, red b = red a → b ∈ A := by
  by_cases hs : ∃ i, IsSplit A i
  · obtain ⟨i₀, hi₀⟩ := hs
    refine ⟨i₀, fun a ha hai b hb => ?_⟩
    by_contra hbA
    exact hai (hA _ _ ⟨⟨a, ha, rfl⟩, b, hbA, hb⟩ hi₀)
  · push Not at hs
    refine ⟨0, fun a ha _ b hb => ?_⟩
    by_contra hbA
    exact hs _ ⟨⟨a, ha, rfl⟩, b, hbA, hb⟩

/-- With `p²` dividing the order of its block-keeping group, a chord has at most one split
class. -/
theorem isSplit_eq_of_sq_dvd (hlt : q < p) (A : Finset (ZMod (q * p)))
    (h : p ^ 2 ∣ Nat.card (keepGroup (blocks A))) :
    ∀ i i', IsSplit A i → IsSplit A i' → i = i' := by
  obtain ⟨s, hs, hstep, hred, hskew⟩ := exists_skew_of_sq_dvd hlt (blocks A) (blocks_image_add A) h
  exact fun i i' => isSplit_eq hlt.ne hs hstep hred hskew

/-- **A note clock of `q p` notes, `q < p` primes, is BCI.** -/
theorem isBCI_primeProduct (hlt : q < p) : IsBCI (q * p) := by
  intro A B hAB h
  obtain ⟨e, he⟩ := h
  have hS := NerveIso.blocks_image hAB e he
  by_cases hsq : p ^ 2 ∣ Nat.card (keepGroup (blocks A))
  · have hsqB : p ^ 2 ∣ Nat.card (keepGroup (blocks B)) := by
      rwa [← card_keepGroup_eq e hS]
    obtain ⟨i₀, hi₀⟩ := exists_full (isSplit_eq_of_sq_dvd hlt B hsqB)
    obtain ⟨f, hf, hfk⟩ := exists_conj_fib hlt (blocks A) (blocks B) (blocks_image_add A _)
      (fib_le_keepGroup i₀ hi₀) e hS
    obtain ⟨hred, haff⟩ := cols hfk
    exact affineEquiv_of_cols hlt.ne hAB f hf hred haff (isSplit_eq_of_sq_dvd hlt A hsq)
  · obtain ⟨f, hf, u, v, huv, hfx⟩ := exists_affine_of_not_sq_dvd hlt.ne (blocks A) (blocks B)
      (blocks_image_add A) (blocks_image_add B) e hS hsq
    exact affineEquiv_of_blocks f hf u v (f 0) huv hfx

end OrbitCover.PrimeProduct
