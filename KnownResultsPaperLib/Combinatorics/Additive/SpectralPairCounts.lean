module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralUnusedPrime
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import PaperLib.RingTheory.RootsOfUnity.VanishingSum

/-!
# What the numbers of pairs of a spectral rhythm satisfy

Let `A` be a rhythm on `n` pulses, with a spectrum `B`. For a divisor `g` of `n`, `pairsGcd A g`
counts the ordered pairs of `A` whose difference has order `n / g`; `pairsDvd A e` counts those
that agree modulo `e`; `power A d` is the sum of `|A(ζ)|²` over the roots of unity `ζ` of order
`d`.

* `sum_power`: over the divisors `d` of `e`, the `power A d` add up to `e` times `pairsDvd A e`.
  With `power_nonneg` these are Delsarte's inequalities, on the cycle.
* `power_ge_totient`: if `Φ_d` does not divide the mask of `A`, then `φ(d) ≤ power A d`, by AM-GM
  on the integer norm of `A(ζ)` in the `d`-th cyclotomic field.
* `pairsGcd_eq_zero`: a difference of order `d` in `B` needs `Φ_d` in the mask of `A`, and then
  `power A d = 0` (`power_eq_zero`).
* `pairsDvd_le`: the classes modulo the cofactor of a prime are small.
* `card_class_modEq`: let `p` be a prime that does not divide `s`. If for each `d > 1` dividing `s`
  some `Φ_{p^i d}` divides the mask of `A`, the classes of `A` modulo `s` have the same number of
  points modulo `p`, because `Φ_{p^i d}` is a power of `Φ_d` modulo `p` and `X ^ s - 1` is
  square-free there. If `p` does not divide the size, no class is empty
  (`le_card_of_cyclotomic_dvd`). The size gives the common residue (`card_class_modEq_of_mul`), so many pairs
  agree modulo `s` (`le_pairsDvd_add`).
* `exists_isTiling_of_pairsGcd_eq_zero`: if the pairs of `A` avoid the orders of a standard set of
  the right size, `A` tiles.

A. Uyar uses the reduction modulo a prime in *Fuglede's conjecture on cyclic groups of orders p^n m
and p^n q^a m*, preprint, doi:10.5281/zenodo.25109611, §5.2 p. 9. No source is known to us for this
use of it. The file `SpectralPairTree.lean` turns all this into a finite check for a given size.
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

/-- The number of ordered pairs of `A` that agree modulo `e`. -/
def pairsDvd (A : Finset (ZMod n)) (e : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun x => e ∣ (x.1 - x.2).val).card

/-- The sum of `|A(ζ)|²` over the roots of unity `ζ` of order `d`. -/
noncomputable def power (A : Finset (ZMod n)) (d : ℕ) : ℝ :=
  ∑ ξ : ZMod n with n / Nat.gcd ξ.val n = d, Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ)))

theorem power_nonneg (A : Finset (ZMod n)) (d : ℕ) : 0 ≤ power A d :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem power_eq_zero {A : Finset (ZMod n)} {d : ℕ} (h : cyclotomic d ℤ ∣ setMaskPoly A) :
    power A d = 0 :=
  Finset.sum_eq_zero fun ξ hξ => by
    rw [Complex.normSq_eq_zero, sum_stdAddChar_neg_eq_zero_iff, (Finset.mem_filter.1 hξ).2]
    exact h

/-- The value of the character at `ξ` is a primitive root of unity of the order of `ξ`. -/
theorem isPrimitiveRoot_stdAddChar (ξ : ZMod n) :
    IsPrimitiveRoot (stdAddChar ξ : ℂ) (n / Nat.gcd ξ.val n) := by
  have h := UnusedPrime.isPrimitiveRoot_zeta (N := n)
  rw [UnusedPrime.stdAddChar_eq_zeta_pow, IsPrimitiveRoot.iff_orderOf,
    (h.isOfFinOrder (NeZero.ne n)).orderOf_pow, ← h.eq_orderOf, Nat.gcd_comm]

/-- A sum over the primitive roots of order `d` is a sum over the frequencies of order `d`. -/
theorem sum_primitiveRoots_eq {d : ℕ} (hd : d ∣ n) (f : ℂ → ℝ) :
    ∑ z ∈ primitiveRoots d ℂ, f z =
      ∑ ξ : ZMod n with n / Nat.gcd ξ.val n = d, f (stdAddChar ξ) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  refine (Finset.sum_bij (fun ξ _ => stdAddChar ξ) (fun ξ hξ => ?_)
    (fun ξ _ ξ' _ h => injective_stdAddChar h) (fun z hz => ?_) fun _ _ => rfl).symm
  · exact (mem_primitiveRoots hd0).2 ((Finset.mem_filter.1 hξ).2 ▸ isPrimitiveRoot_stdAddChar ξ)
  · have hz' := (mem_primitiveRoots hd0).1 hz
    obtain ⟨i, -, hi⟩ := (UnusedPrime.isPrimitiveRoot_zeta (N := n)).eq_pow_of_pow_eq_one
      ((hz'.pow_eq_one_iff_dvd n).2 hd)
    have hi' : (stdAddChar (i : ZMod n) : ℂ) = z := by
      rw [← hi, UnusedPrime.zeta, ← AddChar.map_nsmul_eq_pow, nsmul_one]
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hi' ▸ isPrimitiveRoot_stdAddChar (i : ZMod n)).unique hz'⟩, hi'⟩

private theorem power_ge_totient_aux {A : Finset (ZMod n)} {d : ℕ}
    (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {d} ℚ K] (hd : d ∣ n)
    (h : ¬ cyclotomic d ℤ ∣ setMaskPoly A) : (d.totient : ℝ) ≤ power A d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have : NeZero d := ⟨hd0.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec d ℚ K
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {d} ℚ K
  set ζ := IsCyclotomicExtension.zeta d ℚ K
  set x : K := aeval ζ (setMaskPoly A)
  have hirr := cyclotomic.irreducible_rat hd0
  -- `power A d` is the sum of the `|σ x|²` over the complex embeddings `σ`
  have hpow : power A d = ∑ σ : K →ₐ[ℚ] ℂ, Complex.normSq (σ x) := by
    have h1 : ∀ σ : K →ₐ[ℚ] ℂ, σ x = aeval (hζ.embeddingsEquivPrimitiveRoots ℂ hirr σ : ℂ)
        (setMaskPoly A) := fun σ => by
      rw [hζ.embeddingsEquivPrimitiveRoots_apply_coe]
      exact (aeval_algHom_apply (σ.restrictScalars ℤ) ζ _).symm
    simp_rw [h1]
    rw [(hζ.embeddingsEquivPrimitiveRoots ℂ hirr).sum_comp
      (fun z => Complex.normSq (aeval (z : ℂ) (setMaskPoly A))),
      Finset.sum_coe_sort (primitiveRoots d ℂ) fun z => Complex.normSq (aeval z (setMaskPoly A)),
      sum_primitiveRoots_eq hd, power]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Complex.normSq_conj (∑ a ∈ A, _), map_sum (starRingEnd ℂ), setMaskPoly_def,
      map_sum (aeval _)]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [← AddChar.map_neg_eq_conj, neg_neg, map_pow, aeval_X, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul, ZMod.natCast_zmod_val]
  -- their product is the square of the norm of `x`, a nonzero integer
  have hprod : 1 ≤ ∏ σ : K →ₐ[ℚ] ℂ, Complex.normSq (σ x) := by
    have hint : IsIntegral ℤ x := by
      simp only [x, setMaskPoly_def, map_sum]
      exact IsIntegral.sum _ fun a _ => by simpa using (hζ.isIntegral hd0).pow a.val
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hint)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hz
      exact h ((hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hd0.ne' _).1 hz)
    have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    rw [← map_prod, ← h2, ← hz]
    simp only [algebraMap_int_eq, eq_intCast, map_intCast, Complex.normSq_intCast]
    exact_mod_cast Int.add_one_le_iff.2 (mul_self_pos.2 hz0)
  -- AM-GM
  have hcard : (∑ _σ : K →ₐ[ℚ] ℂ, (1 : ℝ)) = d.totient := by
    rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ K ℂ,
      IsCyclotomicExtension.finrank K hirr, nsmul_one]
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd0
  have hamgm := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ))
    (fun σ : K →ₐ[ℚ] ℂ => Complex.normSq (σ x)) (fun _ _ => zero_le_one) (hcard ▸ hφ)
    fun _ _ => Complex.normSq_nonneg _
  simp only [Real.rpow_one, one_mul, hcard, ← hpow] at hamgm
  have := (Real.one_le_rpow hprod (inv_nonneg.2 hφ.le)).trans hamgm
  rwa [le_div_iff₀ hφ, one_mul] at this

/-- If `Φ_d` does not divide the mask of `A`, the sum of `|A(ζ)|²` over the roots of unity `ζ` of
order `d` is at least `φ(d)`, by AM-GM on the integer norm of `A(ζ)` in the `d`-th cyclotomic
field. -/
theorem power_ge_totient {A : Finset (ZMod n)} {d : ℕ} (hd : d ∣ n)
    (h : ¬ cyclotomic d ℤ ∣ setMaskPoly A) : (d.totient : ℝ) ≤ power A d :=
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  power_ge_totient_aux (CyclotomicField d ℚ) hd h

theorem pairsDvd_eq_sum {e : ℕ} (he : e ∣ n) (A : Finset (ZMod n)) :
    pairsDvd A e = ∑ g ∈ n.divisors with e ∣ g, pairsGcd A g := by
  classical
  unfold pairsDvd pairsGcd
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Nat.gcd (x.1 - x.2).val n)
    (t := n.divisors.filter (e ∣ ·))]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact ((Finset.mem_filter.1 hg).2.trans h.symm.dvd).trans (Nat.gcd_dvd_left _ _)
  · intro x hx
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Nat.mem_divisors.2
      ⟨Nat.gcd_dvd_right _ _, NeZero.ne n⟩, Nat.dvd_gcd hx' he⟩)

theorem pairsGcd_self (A : Finset (ZMod n)) : pairsGcd A n = A.card := by
  classical
  unfold pairsGcd
  rw [← Finset.card_image_of_injective A (f := fun a => (a, a)) fun a b h => congrArg Prod.fst h]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, -⟩, h⟩
    have h1 : n ∣ (a - b).val := h.symm.dvd.trans (Nat.gcd_dvd_left _ _)
    have h2 := (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _))
    exact ⟨a, ha, rfl, sub_eq_zero.1 h2⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ⟨⟨hc, hc⟩, by simp⟩

omit [NeZero n] in
theorem pairsDvd_one (A : Finset (ZMod n)) : pairsDvd A 1 = A.card ^ 2 := by
  simp [pairsDvd, sq]

/-- **Parseval on a subgroup.** -/
theorem sum_power {e : ℕ} (he : e ∣ n) (A : Finset (ZMod n)) :
    ∑ d ∈ e.divisors, power A d = e * pairsDvd A e := by
  classical
  obtain ⟨l, hl⟩ := he
  have hn := NeZero.pos n
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hl; lia
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hl; lia
  have : NeZero e := ⟨he0.ne'⟩
  have hen : e ∣ n := ⟨l, hl⟩
  have hnl : n = l * e := hl.trans (mul_comm _ _)
  -- the frequencies of order dividing `e` are the multiples of `l`
  have hmem : ∀ ξ : ZMod n, n / Nat.gcd ξ.val n ∈ e.divisors ↔ l ∣ ξ.val := by
    intro ξ
    have hg0 : 0 < Nat.gcd ξ.val n := Nat.gcd_pos_of_pos_right _ hn
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right ξ.val n
    have hq : n / Nat.gcd ξ.val n = c := Nat.div_eq_of_eq_mul_right hg0 hc
    rw [hq, Nat.mem_divisors, and_iff_left he0.ne']
    constructor
    · rintro ⟨k, rfl⟩
      refine Dvd.dvd.trans ⟨k, ?_⟩ (Nat.gcd_dvd_left ξ.val n)
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at he0
      refine Nat.eq_of_mul_eq_mul_right hc0 ?_
      rw [← hc, hnl]; ring
    · intro h
      obtain ⟨k, hk⟩ := Nat.dvd_gcd h (Dvd.intro_left e hl.symm)
      refine ⟨k, Nat.eq_of_mul_eq_mul_left hl0 ?_⟩
      rw [← hnl, hc, hk]; ring
  have h1 : ∑ d ∈ e.divisors, power A d =
      ∑ ξ : ZMod n with l ∣ ξ.val, Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ))) := by
    unfold power
    rw [Finset.sum_fiberwise_eq_sum_filter]
    exact Finset.sum_congr (Finset.filter_congr fun ξ _ => hmem ξ) fun _ _ => rfl
  -- the multiples of `l`, by their quotients
  have h2 : ∀ x : ZMod n, ∑ ξ : ZMod n with l ∣ ξ.val, (stdAddChar (x * ξ) : ℂ) =
      if e ∣ x.val then (e : ℂ) else 0 := by
    intro x
    have h3 : ∑ ξ : ZMod n with l ∣ ξ.val, (stdAddChar (x * ξ) : ℂ) =
        ∑ t : ZMod e, stdAddChar (t * ZMod.castHom hen (ZMod e) x) := by
      refine Finset.sum_bij' (fun ξ _ => ((ξ.val / l : ℕ) : ZMod e))
        (fun t _ => ((l * t.val : ℕ) : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
      · intro t _
        have h4 : l * t.val < n := by
          rw [hnl]; exact Nat.mul_lt_mul_of_pos_left t.val_lt hl0
        rw [Finset.mem_filter, ZMod.val_natCast_of_lt h4]
        exact ⟨Finset.mem_univ _, dvd_mul_right _ _⟩
      · intro ξ hξ
        have h5 := (Finset.mem_filter.1 hξ).2
        have h6 : ξ.val / l < e := Nat.div_lt_of_lt_mul (hnl ▸ ξ.val_lt)
        rw [ZMod.val_natCast_of_lt h6, Nat.mul_div_cancel' h5, ZMod.natCast_zmod_val]
      · intro t _
        have h4 : l * t.val < n := by
          rw [hnl]; exact Nat.mul_lt_mul_of_pos_left t.val_lt hl0
        rw [ZMod.val_natCast_of_lt h4, Nat.mul_div_cancel_left _ hl0, ZMod.natCast_zmod_val]
      · intro ξ hξ
        have h5 := (Finset.mem_filter.1 hξ).2
        conv_lhs => rw [eq_intCast_mul_of_dvd h5]
        rw [stdAddChar_mul_mul hnl hen, mul_comm]
        norm_cast
    rw [h3, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar e), ZMod.card]
    have h7 : ZMod.castHom hen (ZMod e) x = 0 ↔ e ∣ x.val := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    simp only [h7]
    push_cast
    rfl
  rw [h1, ← Complex.ofReal_inj, Complex.ofReal_sum]
  have h8 : ∀ ξ : ZMod n, ((Complex.normSq (∑ a ∈ A, stdAddChar (-(a * ξ))) : ℝ) : ℂ) =
      ∑ x ∈ A ×ˢ A, stdAddChar ((x.1 - x.2) * ξ) := by
    intro ξ
    rw [← Complex.mul_conj, map_sum, mul_comm, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_neg_eq_conj, neg_neg, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [h8]
  rw [Finset.sum_comm]
  simp only [h2]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pairsDvd]
  push_cast
  ring

/-- A pair of a spectrum gives a divisor of the mask. -/
theorem pairsGcd_eq_zero {A B : Finset (ZMod n)} (h : ZMod.IsSpectralPair A B) {g : ℕ}
    (hg : g ≠ n) (hd : ¬ cyclotomic (n / g) ℤ ∣ setMaskPoly A) : pairsGcd B g = 0 := by
  unfold pairsGcd
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx h1
  obtain ⟨hb, hb'⟩ := Finset.mem_product.1 hx
  refine hd (h1 ▸ cyclotomic_dvd_of_isSpectralPair h hb hb' fun h2 => hg ?_)
  rw [← h1, h2, sub_self, ZMod.val_zero, Nat.gcd_zero_left]

end Counts

section Classes

variable {n : ℕ} [NeZero n]

/-- The pairs that agree modulo `s` are counted by the classes modulo `s`. -/
theorem pairsDvd_eq_sum_sq {s : ℕ} (hs : s ∣ n) (A : Finset (ZMod n)) :
    pairsDvd A s = ∑ y ∈ Finset.range s, (A.filter fun a => a.val % s = y).card ^ 2 := by
  classical
  have hs0 : 0 < s := Nat.pos_of_dvd_of_pos hs (NeZero.pos n)
  unfold pairsDvd
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x.1.val % s) (t := Finset.range s)
    fun x _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hs0))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, dvd_val_sub_iff hs]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩
    exact ⟨⟨ha, h2⟩, hb, h1 ▸ h2⟩
  · rintro ⟨⟨ha, h1⟩, hb, h2⟩
    exact ⟨⟨⟨ha, hb⟩, h1.trans h2.symm⟩, h1⟩

theorem card_eq_sum_class_of_dvd {s : ℕ} (hs : s ∣ n) (A : Finset (ZMod n)) :
    A.card = ∑ y ∈ Finset.range s, (A.filter fun a => a.val % s = y).card :=
  Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_range.2
    (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hs (NeZero.pos n))))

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
      have h2 : (X : (ZMod p)[X]) ^ s - 1 ∣ X ^ b.val - X ^ (b.val % s) := by
        conv_rhs => rw [← Nat.mod_add_div b.val s, Nat.add_mul_mod_self_left, Nat.mod_mod, pow_add,
          pow_mul]
        have h3 : (X : (ZMod p)[X]) ^ s - 1 ∣ (X ^ s) ^ (b.val / s) - 1 := by
          simpa using sub_dvd_pow_sub_pow (X ^ s : (ZMod p)[X]) 1 (b.val / s)
        rw [show (X : (ZMod p)[X]) ^ (b.val % s) * (X ^ s) ^ (b.val / s) - X ^ (b.val % s) =
          X ^ (b.val % s) * ((X ^ s) ^ (b.val / s) - 1) by ring]
        exact h3.mul_left _
      refine Dvd.dvd.trans ⟨X - 1, ?_⟩ h2
      rw [geom_sum_mul]
    exact (dvd_sub_right hgeom).1 h1
  have hcoeff : ∀ i, P.coeff i = ((A.filter fun a => a.val % s = i).card : ZMod p) := by
    intro i
    rw [hP, finsetSum_coeff]
    simp only [coeff_X_pow, eq_comm (a := i)]
    rw [Finset.sum_boole]
  obtain ⟨c, hc⟩ := hPd
  have hmon : (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]).Monic := monic_geom_sum_X hs0.ne'
  have hgc : ∀ i < s, (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]).coeff i = 1 := by
    intro i hi
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi)]
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ⟨0, fun y _ => by rw [← hcoeff, hc, mul_zero, coeff_zero]⟩
  have hdegP : P.natDegree ≤ s - 1 := by
    refine (natDegree_sum_le_of_forall_le _ _ fun a _ => ?_)
    rw [natDegree_X_pow]
    have := Nat.mod_lt a.val hs0
    lia
  have hdegG : s - 1 ≤ (∑ i ∈ Finset.range s, X ^ i : (ZMod p)[X]).natDegree :=
    le_natDegree_of_ne_zero (by rw [hgc _ (by lia)]; exact one_ne_zero)
  have hcdeg : c.natDegree = 0 := by
    have := hmon.natDegree_mul' hc0
    rw [← hc] at this
    lia
  refine ⟨c.coeff 0, fun y hy => ?_⟩
  rw [← hcoeff, hc, eq_C_of_natDegree_eq_zero hcdeg, coeff_mul_C, hgc y hy, one_mul, coeff_C_zero]

/-- When the classes modulo `s` have the same number of points modulo `p`, and the size is prime to
`p`, no class is empty. -/
theorem le_card_of_cyclotomic_dvd {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)} (hpA : ¬ p ∣ A.card)
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) :
    s ≤ A.card := by
  obtain ⟨c, hc⟩ := card_class_modEq hp hps hs h
  rw [card_eq_sum_class_of_dvd hs A] at hpA ⊢
  refine le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum _ _ 1 fun y hy => ?_)
  by_contra h0
  refine hpA (Finset.dvd_sum fun z hz => (ZMod.natCast_eq_zero_iff _ _).1 ?_)
  rw [hc z (Finset.mem_range.1 hz), ← hc y (Finset.mem_range.1 hy), Nat.lt_one_iff.1 (not_le.1 h0),
    Nat.cast_zero]

/-- The common residue is the one that the size gives. -/
theorem card_class_modEq_of_mul {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)}
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) {α : ℕ}
    (hα : s * α ≡ A.card [MOD p]) {y : ℕ} (hy : y < s) :
    (A.filter fun a => a.val % s = y).card ≡ α [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := card_class_modEq hp hps hs h
  have h1 := congrArg (Nat.cast (R := ZMod p)) (card_eq_sum_class_of_dvd hs A)
  rw [Nat.cast_sum, Finset.sum_congr rfl fun y hy => hc y (Finset.mem_range.1 hy),
    ← (ZMod.natCast_eq_natCast_iff _ _ _).2 hα, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_mul] at h1
  have hs0 : (s : ZMod p) ≠ 0 := fun h2 => hps ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  rw [← ZMod.natCast_eq_natCast_iff, hc y hy, mul_left_cancel₀ hs0 h1]

/-- So many pairs agree modulo `s`. The bound is sharp when the classes have `α` or `α + p`
points. -/
theorem le_pairsDvd_add {p s : ℕ} (hp : p.Prime) (hps : ¬ p ∣ s) (hs : s ∣ n)
    {A : Finset (ZMod n)}
    (h : ∀ d ∈ s.divisors.erase 1, ∃ i, cyclotomic (p ^ i * d) ℤ ∣ setMaskPoly A) {α : ℕ}
    (hα : s * α ≡ A.card [MOD p]) :
    (2 * α + p) * A.card ≤ pairsDvd A s + s * (α * (α + p)) := by
  have h3 : s * (α * (α + p)) = ∑ _y ∈ Finset.range s, α * (α + p) := by simp
  rw [pairsDvd_eq_sum_sq hs, h3, ← Finset.sum_add_distrib, card_eq_sum_class_of_dvd hs A,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.1
    (card_class_modEq_of_mul hp hps hs h hα (Finset.mem_range.1 hy)).symm)
  generalize (A.filter fun a => a.val % s = y).card = u at ht
  have h4 : (u : ℤ) = α + p * t := by linarith
  have h5 : 0 ≤ t * (t - 1) := by
    rcases le_or_gt t 0 with h6 | h6
    · exact mul_nonneg_of_nonpos_of_nonpos h6 (by lia)
    · exact mul_nonneg h6.le (by lia)
  zify
  rw [h4]
  nlinarith [mul_nonneg (sq_nonneg (p : ℤ)) h5]

/-- The classes modulo the cofactor of a prime are small. -/
theorem pairsDvd_le {p k r : ℕ} [NeZero (p ^ k * r)] (hp : p.Prime) (hr : 0 < r)
    (hpr : p.Coprime r) {A B : Finset (ZMod (p ^ k * r))} (h : ZMod.IsSpectralPair A B) {v : ℕ}
    (hv : ¬ p ^ (v + 1) ∣ A.card) : pairsDvd B r ≤ p ^ v * A.card := by
  rw [pairsDvd_eq_sum_sq (dvd_mul_left r _), h.card_eq,
    card_eq_sum_class_of_dvd (dvd_mul_left r (p ^ k)) B, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [sq]
  refine Nat.mul_le_mul_right _ ((card_class_le hp hr hpr h y).trans
    (Nat.pow_le_pow_right hp.pos ?_))
  by_contra h1
  exact hv ((pow_dvd_pow p (by lia)).trans (pow_card_levels_dvd hp (dvd_mul_right _ r) A))

/-- The greatest common divisor `g` of a difference of the standard set of `S`: at each prime, `g` has
its full exponent in `n`, or the next power is in `S`. -/
theorem mem_of_mem_divSet_standard {S : Finset ℕ} {g : ℕ}
    (hg : g ∈ divSet (spectrumStandardSet n S)) : g ∣ n ∧ ∀ p ∈ n.primeFactors, ∀ v, p ^ v ∣ g →
      ¬ p ^ (v + 1) ∣ g → p ^ (v + 1) ∣ n → p ^ (v + 1) ∈ S := by
  obtain ⟨hgn, hall⟩ := mem_divSet_spectrumStandardSet_iff.1 hg
  refine ⟨hgn, fun p hp v h1 h2 h3 => ?_⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [hpp.pow_dvd_iff_le_factorization (ne_zero_of_dvd_ne_zero (NeZero.ne n) hgn)] at h1 h2
  rw [hpp.pow_dvd_iff_le_factorization (NeZero.ne n)] at h3
  obtain rfl : v = g.factorization p := by lia
  exact (hall p hp).resolve_left (by lia)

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
