module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrime
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Reduction modulo a prime, and the pairs of a spectral rhythm

Let `A` be a rhythm on `n` pulses. For a divisor `g` of `n`, `pairsGcd A g` counts the ordered pairs of
`A` whose difference has order `n / g`.

* `card_class_modEq`: let `p` be a prime that does not divide `s`. If for each `d > 1` dividing `s`
  some `Φ_{p^i d}` divides the mask of `A`, the classes of `A` modulo `s` have the same number of
  points modulo `p`, because `Φ_{p^i d}` is a power of `Φ_d` modulo `p` and `X ^ s - 1` is
  square-free there. If `p` does not divide the size, no class is empty
  (`le_card_of_cyclotomic_dvd`).
* `exists_isTiling_of_pairsGcd_eq_zero`: if the pairs of `A` avoid the orders of a standard set of
  the right size, `A` tiles.

The reduction modulo a prime is used by A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m
and p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611, §5.2 p. 9, and, modulo 2, to show
that no class is empty, by S. Gengorō, *Fuglede's conjecture on cyclic groups of order p²q²r²*,
preprint (not refereed), v3, doi:10.5281/zenodo.25019332, Lemma 4.2.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Counts

variable {n : ℕ} [NeZero n]

/-- The number of ordered pairs of `A` whose difference has greatest common divisor `g` with `n`,
so order `n / g`. -/
def pairsGcd (A : Finset (ZMod n)) (g : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun x => Nat.gcd (x.1 - x.2).val n = g).card

end Counts

section Classes

variable {n : ℕ} [NeZero n]

/-- **Reduction modulo a prime.** Let `s` divide `n`, `p` a prime that does not divide `s`. If for
every `d > 1` dividing `s` some `Φ_{p^i d}` divides the mask of `A`, the classes of `A` modulo `s`
have the same number of points modulo `p`. -/
theorem card_class_modEq {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)}
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) :
    ∃ c : ZMod p, ∀ y < s, (((A.filter fun a => a.val % s = y).card : ℕ) : ZMod p) = c := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs (NeZero.pos n)
  have hdvd : ∀ d ∈ s.divisors.erase 1,
      cyclotomic d (ZMod p) ∣ (setMaskPoly A).map (Int.castRingHom (ZMod p)) := by
    intro d hd
    obtain ⟨i, hi⟩ := h d hd
    have h2 := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hi
    rw [map_cyclotomic] at h2
    refine Dvd.dvd.trans ?_ h2
    have hpd : ¬ p ∣ d := fun h3 => hps (h3.trans
      (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)))
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [pow_zero, one_mul]
    · rw [cyclotomic_mul_prime_pow_eq (ZMod p) hpd h0]
      exact dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hp.one_lt (by lia)))
  have hsq : Squarefree (X ^ s - 1 : (ZMod p)[X]) := by
    refine (X_pow_sub_one_separable_iff.2 ?_).squarefree
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hgeom : (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]) ∣
      (setMaskPoly A).map (Int.castRingHom (ZMod p)) := by
    rw [← prod_cyclotomic_eq_geom_sum hs0]
    refine Finset.prod_dvd_of_isRelPrime ?_ hdvd
    intro d hd d' hd' hdd
    rw [← prod_cyclotomic_eq_X_pow_sub_one hs0] at hsq
    have hdm := Finset.mem_of_mem_erase hd
    have hdm' := Finset.mem_erase.2 ⟨hdd.symm, Finset.mem_of_mem_erase hd'⟩
    rw [← Finset.mul_prod_erase _ _ hdm, ← Finset.mul_prod_erase _ _ hdm', ← mul_assoc] at hsq
    exact (squarefree_mul_iff.1 (hsq.squarefree_of_dvd (dvd_mul_right _ _))).1
  set P : (ZMod p)[X] := ∑ a ∈ A, X ^ (a.val % s) with hP
  have hPd : (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]) ∣ P := by
    have h1 : (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]) ∣
        (setMaskPoly A).map (Int.castRingHom (ZMod p)) - P := by
      rw [setMaskPoly_def, Polynomial.map_sum, hP, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun b _ => ?_
      rw [Polynomial.map_pow, map_X]
      exact (Dvd.intro _ (geom_sum_mul _ _)).trans (X_pow_sub_one_dvd_X_pow_sub_X_pow_mod s b.val)
    exact (dvd_sub_right hgeom).1 h1
  have hcoeff : ∀ i, P.coeff i = ((A.filter fun a => a.val % s = i).card : ZMod p) := by
    intro i
    rw [hP, finsetSum_coeff]
    simp only [coeff_X_pow, eq_comm (a := i)]
    rw [Finset.sum_boole]
  have hgc : ∀ i < s, (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]).coeff i = 1 := by
    intro i hi
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi)]
  obtain ⟨c, hc⟩ : ∃ c, P = C c * ∑ i ∈ Finset.range s, X ^ i := ⟨_,
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_geom_sum_X hs0.ne') hPd
    ((natDegree_sum_le_of_forall_le (n := s - 1) _ _ fun a _ => by
      rw [natDegree_X_pow]
      have := Nat.mod_lt a.val hs0
      lia).trans (le_natDegree_of_ne_zero (by rw [hgc _ (by lia)]; exact one_ne_zero)))⟩
  exact ⟨c, fun y hy => by rw [← hcoeff, hc, coeff_C_mul, hgc y hy, mul_one]⟩

/-- When the classes modulo `s` have the same number of points modulo `p`, and the size is prime to
`p`, no class is empty. -/
theorem le_card_of_cyclotomic_dvd {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)} (hpA : ¬ p ∣ A.card)
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) :
    s ≤ A.card := by
  obtain ⟨c, hc⟩ := card_class_modEq hp hps hs h
  rw [card_eq_sum_class hs A] at hpA ⊢
  refine le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum _ _ 1 fun y hy => ?_)
  by_contra h0
  refine hpA (Finset.dvd_sum fun z hz => (ZMod.natCast_eq_zero_iff _ _).1 ?_)
  rw [hc z (Finset.mem_range.1 hz), ← hc y (Finset.mem_range.1 hy), Nat.lt_one_iff.1 (not_le.1 h0),
    Nat.cast_zero]

/-- **Standard complements.** If no difference of `A` has the greatest common divisor of a
difference of the standard set of `S`, and the sizes multiply to `n`, then `A` tiles. -/
theorem exists_isTiling_of_pairsGcd_eq_zero {A : Finset (ZMod n)} (hA : A.Nonempty) {S : Finset ℕ}
    (hS : S ⊆ n.divisors.filter IsPrimePow) (hcard : A.card * ∏ s ∈ S, s.minFac = n)
    (h : ∀ g ∈ n.divisors.erase n, (∀ p ∈ n.primeFactors, ∀ v, p ^ v ∣ g → ¬ p ^ (v + 1) ∣ g →
      p ^ (v + 1) ∣ n → p ^ (v + 1) ∈ S) → pairsGcd A g = 0) : ∃ C, IsTiling A C := by
  classical
  have hself : ∀ X : Finset (ZMod n), X.Nonempty → n ∈ divSet X := by
    rintro X ⟨x, hx⟩
    exact mem_divSet_iff.2 ⟨x, hx, x, hx, by rw [sub_self, ZMod.val_zero, Nat.gcd_zero_left]⟩
  have hc := card_spectrumStandardSet hS
  refine ⟨spectrumStandardSet n S,
    isTiling_iff_card_mul_and_divSet_inter.2 ⟨by rw [hc, hcard], ?_⟩⟩
  refine Finset.Subset.antisymm (fun g hg => ?_) (Finset.singleton_subset_iff.2
    (Finset.mem_inter.2 ⟨hself _ hA, hself _ (Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => by
      rw [← hc, h0, mul_zero] at hcard; exact NeZero.ne n hcard.symm))⟩))
  rw [Finset.mem_singleton]
  by_contra hne
  obtain ⟨hgA, hgC⟩ := Finset.mem_inter.1 hg
  obtain ⟨hgn, hall⟩ := mem_of_mem_divSet_standard hgC
  have h0 := h g (Finset.mem_erase.2 ⟨hne, Nat.mem_divisors.2 ⟨hgn, NeZero.ne n⟩⟩) hall
  obtain ⟨x, hx, x', hx', hxx⟩ := mem_divSet_iff.1 hgA
  rw [pairsGcd, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mk_mem_product hx hx') hxx

end Classes

end TilingCanons
