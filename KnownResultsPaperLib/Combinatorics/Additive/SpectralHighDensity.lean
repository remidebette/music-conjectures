module

public import KnownResultsPaperLib.Combinatorics.Additive.CovenMeyerowitzConjecture
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement

/-!
# Spectral sets with more than a sixth of the pulses

On a pulse cycle of `n` pulses, of any length, let `Λ` be the spectrum of a nonempty set, with
`n < 6 |Λ|`. Then

* `n = b |Λ|` with `1 ≤ b ≤ 5` (`exists_card_mul_eq_of_lt_six_mul`);
* all the sets with spectrum `Λ` have one tiling complement in common
  (`hasCommonComplement_of_lt_six_mul`).

So a set with more than a sixth of the pulses tiles exactly when it is spectral
(`isTiling_iff_isSpectral_of_lt_six_mul`).

**Source.** J. Liang, *High-density spectral sets in finite cyclic groups*, preprint (not refereed),
doi:10.5281/zenodo.24092725, Theorem 1.1 p. 1, with its Lemmas 2.1 and 3.1. Tile ⇒ spectral is from
`CovenMeyerowitzConjecture.lean`.

**The proof.** Let `A` have spectrum `Λ`, `m = |A|`.

1. *What a packing leaves free* (`card_mul_eq_or_le_of_packing`; Lemma 2.1 of the source). Let the
   translates `A + t`, `t ∈ T`, be disjoint, and let `W` be the set of pulses left free. The sum
   over `W` of the character of a difference of two elements of `Λ` is zero, as it is over the cycle
   and over each translate. So the `m` characters of `Λ` are orthogonal on `W`, and `W` is empty or
   has at least `m` pulses: `m |T| = n` or `m (|T| + 1) ≤ n`.
2. *One prime* (`exists_packing` in `SpectralCommonComplement.lean`; Lemma 3.1 of the source). If a
   prime `p` has the exponent `a` in `n` and `j < a` in `m`, some `T` of `p ^ (a - j)` elements
   packs with `A`.
3. *Arithmetic* (`eq_one_of_forall_prime`). Write `n / m = K / u` in lowest terms. For each prime
   `p` of `K`, with `p ^ h` its power in `K`, steps 1 and 2 give `K = u p ^ h` or
   `K ≥ u (p ^ h + 1)`. As `K < 6 u`, in the second case `p ^ h ≤ 4`. So either `u` divides `K`, or `K` divides 12,
   and then only `u = 1` is left.
4. So `n = b m` with `b ≤ 5`, a power of a prime, and `hasCommonComplement_of_dvd_card` concludes.
-/

@[expose] public section

namespace TilingCanons

open ZMod

variable {n : ℕ} [NeZero n]

/-- **What a packing leaves free** is nothing, or at least as many pulses as `A` has: if `A` is
spectral and the translates of `A` by the elements of `T` are disjoint, then `|A| |T| = n` or
`|A| (|T| + 1) ≤ n`. -/
theorem card_mul_eq_or_le_of_packing {A Λ T : Finset (ZMod n)} (h : ZMod.IsSpectralPair A Λ)
    (hT : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ d₁ ∈ T, ∀ d₂ ∈ T, x₁ - x₂ = d₁ - d₂ → x₁ = x₂) :
    A.card * T.card = n ∨ A.card * (T.card + 1) ≤ n := by
  classical
  have hinj : Set.InjOn (fun q : ZMod n × ZMod n => q.1 + q.2)
      (A ×ˢ T : Finset (ZMod n × ZMod n)) := by
    rintro ⟨x, t⟩ hq ⟨x', t'⟩ hq' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq hq' he
    obtain rfl := hT x hq.1 x' hq'.1 t' hq'.2 t hq.2 (by linear_combination he)
    exact Prod.ext rfl (add_left_cancel he)
  set S : Finset (ZMod n) := (A ×ˢ T).image fun q => q.1 + q.2 with hS
  have hScard : S.card = A.card * T.card := by
    rw [hS, Finset.card_image_of_injOn hinj, Finset.card_product]
  have hSW : S.card + Sᶜ.card = n := by rw [Finset.card_add_card_compl, ZMod.card]
  rcases Finset.eq_empty_or_nonempty Sᶜ with h0 | ⟨w, hw⟩
  · left
    rw [h0, Finset.card_empty, add_zero] at hSW
    exact hScard.symm.trans hSW
  right
  -- the characters of `Λ` are orthogonal on the free pulses
  have horth : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ∑ x ∈ Sᶜ, (stdAddChar (x * (l - l')) : ℂ) = 0 := by
    intro l hl l' hl' hne
    have h1 : ∑ x : ZMod n, (stdAddChar (x * (l - l')) : ℂ) = 0 := by
      simpa [sub_ne_zero.2 hne, mul_comm] using
        AddChar.sum_mulShift (l - l') (isPrimitive_stdAddChar n)
    have h2 : ∑ x ∈ S, (stdAddChar (x * (l - l')) : ℂ) = 0 := by
      rw [hS, Finset.sum_image hinj, Finset.sum_product_right]
      refine Finset.sum_eq_zero fun t _ => ?_
      simp only [add_mul, AddChar.map_add_eq_mul]
      rw [← Finset.sum_mul, h.sum_stdAddChar_sub_eq_zero hl hl' hne, zero_mul]
    rwa [← Finset.sum_add_sum_compl S, h2, zero_add] at h1
  -- Bessel's inequality at the free pulse `w`
  set g : ZMod n → ℂ := fun x => ∑ l ∈ Λ, stdAddChar ((x - w) * l) with hg
  have hconj : ∀ x, g x * (starRingEnd ℂ) (g x) =
      ∑ l ∈ Λ, ∑ l' ∈ Λ, stdAddChar (-(w * (l - l'))) * stdAddChar (x * (l - l')) := by
    intro x
    rw [hg, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hsum : ∑ x ∈ Sᶜ, g x * (starRingEnd ℂ) (g x) = (Λ.card * Sᶜ.card : ℂ) := by
    simp only [hconj]
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single l]
    · simp
    · intro l' hl' hne
      rw [← Finset.mul_sum, horth l hl l' hl' hne.symm, mul_zero]
    · exact fun hl' => absurd hl hl'
  have hreal : ∑ x ∈ Sᶜ, Complex.normSq (g x) = (Λ.card * Sᶜ.card : ℝ) := by
    have h1 := hsum
    simp only [Complex.mul_conj] at h1
    exact_mod_cast h1
  have hgw : Complex.normSq (g w) = (Λ.card : ℝ) * Λ.card := by
    have : g w = ((Λ.card : ℝ) : ℂ) := by simp [hg]
    rw [this, Complex.normSq_ofReal]
  have hle : (Λ.card : ℝ) * Λ.card ≤ Λ.card * Sᶜ.card := by
    rw [← hgw, ← hreal]
    exact Finset.single_le_sum (f := fun x => Complex.normSq (g x))
      (fun x _ => Complex.normSq_nonneg _) hw
  have hle' : Λ.card * Λ.card ≤ Λ.card * Sᶜ.card := by exact_mod_cast hle
  have hfin : A.card ≤ Sᶜ.card := by
    rw [h.card_eq]
    rcases Nat.eq_zero_or_pos Λ.card with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · exact Nat.le_of_mul_le_mul_left hle' h0
  rw [mul_add_one, ← hScard]
  lia

/-- The arithmetic of step 3: a fraction `K / u` in lowest terms, from 1 up to 6 excluded, is a
whole number when each prime power `q` of `K` has `K = u q` or `K ≥ u (q + 1)`. -/
theorem eq_one_of_forall_prime {K u : ℕ} (hcop : K.Coprime u) (huK : u ≤ K) (hlt : K < 6 * u)
    (h : ∀ p : ℕ, p.Prime → p ∣ K → u * p ^ K.factorization p = K ∨
      u * (p ^ K.factorization p + 1) ≤ K) : u = 1 := by
  by_contra hu1
  have hu0 : 0 < u := by lia
  have hK0 : K ≠ 0 := by lia
  have hndvd : ¬ u ∣ K := fun hd => hu1 (hcop.symm.eq_one_of_dvd hd)
  have h' : ∀ p : ℕ, p.Prime → p ∣ K → u * (p ^ K.factorization p + 1) ≤ K := fun p hp hpK =>
    (h p hp hpK).resolve_left fun he => hndvd ⟨_, he.symm⟩
  have h4 : ∀ p : ℕ, p.Prime → p ∣ K → p ^ K.factorization p ≤ 4 := fun p hp hpK => by
    have h1 : u * (p ^ K.factorization p + 1) < u * 6 := (h' p hp hpK).trans_lt (by lia)
    have := Nat.lt_of_mul_lt_mul_left h1
    lia
  have h12 : K ∣ 12 := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hpk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have h1 : p ^ k ≤ 4 := (Nat.pow_le_pow_right hp.pos
      ((hp.pow_dvd_iff_le_factorization hK0).1 hpk)).trans
        (h4 p hp ((dvd_pow_self p hk.ne').trans hpk))
    have h2 : 0 < p ^ k := pow_pos hp.pos k
    interval_cases p ^ k <;> decide
  have hK : K ≤ 12 := Nat.le_of_dvd (by norm_num) h12
  have hu : u ≤ 12 := huK.trans hK
  have hp2 : 2 ∣ K → u * 3 ≤ K := fun hd => (Nat.mul_le_mul_left u (by
    have := Nat.pow_le_pow_right (n := 2) two_pos
      ((Nat.prime_two.dvd_iff_one_le_factorization hK0).1 hd)
    lia)).trans (h' 2 Nat.prime_two hd)
  have hp3 : 3 ∣ K → u * 4 ≤ K := fun hd => (Nat.mul_le_mul_left u (by
    have := Nat.pow_le_pow_right (n := 3) three_pos
      ((Nat.prime_three.dvd_iff_one_le_factorization hK0).1 hd)
    lia)).trans (h' 3 Nat.prime_three hd)
  have hp4 : 4 ∣ K → u * 5 ≤ K := fun hd => (Nat.mul_le_mul_left u (by
    have := Nat.pow_le_pow_right (n := 2) two_pos
      ((Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hK0).1 hd)
    lia)).trans (h' 2 Nat.prime_two ((by norm_num : 2 ∣ 4).trans hd))
  interval_cases K <;> lia

/-- **Liang, Theorem 1.1, the size.** If a nonempty spectral set has more than a sixth of the `n`
pulses, its size is `n`, `n / 2`, `n / 3`, `n / 4` or `n / 5`. -/
theorem exists_card_mul_eq_of_lt_six_mul {A Λ : Finset (ZMod n)} (hA : A.Nonempty)
    (h : ZMod.IsSpectralPair A Λ) (hlt : n < 6 * A.card) :
    ∃ b, 1 ≤ b ∧ b ≤ 5 ∧ A.card * b = n := by
  have hm0 : 0 < A.card := hA.card_pos
  have hmn : A.card ≤ n := (Finset.card_le_univ A).trans_eq (ZMod.card n)
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨g, K, u, hg, hcop, hK, hu⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left A.card (NeZero.pos n))
  have hu1 : u = 1 := by
    refine eq_one_of_forall_prime hcop ?_ ?_ fun p hp hpK => ?_
    · exact Nat.le_of_mul_le_mul_right (by rw [← hu, ← hK]; exact hmn) hg
    · exact Nat.lt_of_mul_lt_mul_right (a := g) (by rw [mul_assoc, ← hu, ← hK]; exact hlt)
    have hK0 : K ≠ 0 := by rintro rfl; exact hn0 (by rw [hK, zero_mul])
    have hu0 : u ≠ 0 := by rintro rfl; exact hm0.ne' (by rw [hu, zero_mul])
    have hpu : ¬ p ∣ u := fun hd => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpK hd)
    have hfn : n.factorization p = K.factorization p + g.factorization p := by
      conv_lhs => rw [hK]
      rw [Nat.factorization_mul hK0 hg.ne', add_apply]
    have hfm : A.card.factorization p = g.factorization p := by
      rw [hu, Nat.factorization_mul hu0 hg.ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpu, zero_add]
    obtain ⟨T, hTc, hT⟩ := exists_packing (a := n.factorization p) (j := g.factorization p)
      (r := n / p ^ n.factorization p) (Y₀ := Λ) (Nat.ordProj_mul_ordCompl_eq_self n p).symm hp
      (Nat.not_dvd_ordCompl hp hn0) (by lia)
      (by rw [← h.card_eq, ← hfm]; exact Nat.pow_succ_factorization_not_dvd hm0.ne' hp)
    have hTc' : T.card = p ^ K.factorization p := by rw [hTc, hfn, Nat.add_sub_cancel]
    rcases card_mul_eq_or_le_of_packing h (hT A h) with h1 | h1 <;> rw [hTc', hu] at h1
    · left
      refine Nat.eq_of_mul_eq_mul_right hg (Eq.trans ?_ (h1.trans hK))
      ring
    · right
      refine Nat.le_of_mul_le_mul_right (Eq.trans_le ?_ (h1.trans_eq hK)) hg
      ring
  subst hu1
  rw [one_mul] at hu
  refine ⟨K, ?_, ?_, by rw [hu, mul_comm, ← hK]⟩
  · by_contra hK1
    exact hn0 (by rw [hK, show K = 0 by lia, zero_mul])
  · have : K * g < 6 * g := by rw [← hK, ← hu]; exact hlt
    have := Nat.lt_of_mul_lt_mul_right this
    lia

/-- **Liang, Theorem 1.1.** On a pulse cycle of any length `n`, the nonempty sets with one spectrum
`Λ`, `n < 6 |Λ|`, have a tiling complement in common. -/
theorem hasCommonComplement_of_lt_six_mul {Λ : Finset (ZMod n)} (hlt : n < 6 * Λ.card) :
    HasCommonComplement Λ := by
  refine hasCommonComplement_of_imp fun A hA h => ?_
  obtain ⟨b, hb1, hb5, hb⟩ := exists_card_mul_eq_of_lt_six_mul hA h (h.card_eq ▸ hlt)
  obtain ⟨p, k, hp, rfl⟩ : ∃ p k : ℕ, p.Prime ∧ b = p ^ k := by
    interval_cases b
    · exact ⟨2, 0, Nat.prime_two, rfl⟩
    · exact ⟨2, 1, Nat.prime_two, rfl⟩
    · exact ⟨3, 1, Nat.prime_three, rfl⟩
    · exact ⟨2, 2, Nat.prime_two, rfl⟩
    · exact ⟨5, 1, Nat.prime_five, rfl⟩
  have hcop : p.Coprime (n / p ^ n.factorization p) := Nat.coprime_ordCompl hp (NeZero.ne n)
  refine hasCommonComplement_of_dvd_card (Nat.ordProj_mul_ordCompl_eq_self n p).symm hp hcop ?_
  refine (hcop.symm.pow_right k).dvd_of_dvd_mul_right ?_
  rw [← h.card_eq, hb]
  exact Nat.ordCompl_dvd n p

/-- **Fuglede's conjecture for sets with more than a sixth of the pulses**, on a pulse cycle of any
length: such a set tiles exactly when it is spectral. -/
theorem isTiling_iff_isSpectral_of_lt_six_mul {A : Finset (ZMod n)} (hlt : n < 6 * A.card) :
    (∃ C, IsTiling A C) ↔ IsSpectral A := by
  refine ⟨fun ⟨_, hC⟩ => (isSpectral_of_isTiling hC).1, fun h => ?_⟩
  obtain ⟨Λ, hΛ⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 h)
  have hA : A.Nonempty := Finset.card_pos.1 (by lia)
  exact (hasCommonComplement_of_lt_six_mul (hΛ.card_eq ▸ hlt)).exists_isTiling hA hΛ

end TilingCanons
