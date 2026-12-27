module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralSharedComplement
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralThreePrimes
public import KnownResultsPaperLib.Combinatorics.Additive.VuzaConstruction

/-!
# Fuglede's conjecture when one prime is larger than the rest of the length

Let `M` have at most two prime factors and let `q > M` be a prime. On `q M` pulses a nonempty rhythm
tiles if and only if it is spectral (`TilingCanons.fugledeOnClock_prime_mul_of_lt`). So it is on
`72 q` pulses for every prime `q > 72` (`fugledeOnClock_seventyTwo_mul_prime`).

**Source.** G. Somlai, *Fuglede's conjecture on cyclic groups of square-free order: the case of
rapidly growing prime factors*, arXiv:2607.26534v1: step 1 below is his Proposition 3.2 p. 8, for
every `M`; Theorem 1.1 p. 3 is the statement for `M` square-free; the remark p. 10 says what a
general `M` needs, namely one complement for all the sets with a given spectrum. That is the property
`HasCommonComplements`, proved for two prime factors in `SpectralSharedComplement.lean`, with its
sources, and for some lengths with three in the files listed there. This file adds to Somlai's step
the case of `M` with repeated primes. For tilings with one large prime: I. Łaba, I. Londner,
*Splitting for integer tilings*, arXiv:2407.11374v1, Theorem 1.2 p. 2 (not used here). The argument in
full is in `notes/problems/fuglede-large-prime.md`.

**The proof.**

1. For `A` spectral in `ℤ/qM`, `q > M`, one class modulo `q` of the spectrum is a spectrum of
   every voice of `A` (`exists_common_spectrum`): the frequencies that no other frequency meets
   modulo `M` are at most `M`, so some class has none. The class depends only on the spectrum.
2. A common complement of the voices, on the multiples of `q`, completes the set
   (`isTiling_interleave_of_voice`); when `q` does not divide the size it can be removed
   (`HasCommonComplements.hasCommonComplement_of_not_dvd_card`). So common complements pass from `ℤ/M`
   to `ℤ/qM` (`HasCommonComplements.prime_mul_of_lt`). `SpectralPrimeChain.lean` repeats this step.
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section LargePrime

variable {q M : ℕ}

/-- The order of a multiple of `q` in `ℤ/qM`. -/
theorem order_of_dvd (hq : q.Prime) (hqM : q.Coprime M) {x : ℕ} (hx : q ∣ x) :
    q * M / Nat.gcd x (q * M) = M / Nat.gcd x M := by
  rw [hqM.gcd_mul x, Nat.gcd_eq_right hx, Nat.mul_div_mul_left _ _ hq.pos]

/-- The order of a number prime to `q` in `ℤ/qM`. -/
theorem order_of_not_dvd (hq : q.Prime) (hqM : q.Coprime M) {x : ℕ} (hx : ¬ q ∣ x) :
    q * M / Nat.gcd x (q * M) = q * (M / Nat.gcd x M) := by
  rw [hqM.gcd_mul x, Nat.Coprime.symm ((hq.coprime_iff_not_dvd).2 hx), one_mul,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right x M)]

variable [NeZero M] [NeZero (q * M)]

/-- Two elements of `A` agree modulo `M`: so `Φ_q` divides the mask of a spectrum. -/
theorem cyclotomic_prime_dvd_of_lt (hq : q.Prime) (hqM : q.Coprime M)
    {A B : Finset (ZMod (q * M))} (h : ZMod.IsSpectralPair A B) (hlt : M < A.card) :
    cyclotomic q ℤ ∣ setMaskPoly B := by
  obtain ⟨a, ha, a', ha', hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := A) (t := Finset.range M) (f := fun a => a.val % M) (by simpa using hlt)
    fun a _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (NeZero.pos M)))
  have hM := (dvd_val_sub_iff (dvd_mul_left M q) a a').2 he
  have hqn : ¬ q ∣ (a - a').val := fun hd => hne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1
    (Nat.eq_zero_of_dvd_of_lt (hqM.mul_dvd_of_dvd_of_dvd hd hM) (a - a').val_lt)))
  have := cyclotomic_dvd_of_isSpectralPair h.symm ha ha' hne
  rwa [order_of_not_dvd hq hqM hqn, Nat.gcd_eq_right hM, Nat.div_self (NeZero.pos M),
    mul_one] at this

/-- **One class of the spectrum serves for all the voices**, when `q > M`. -/
theorem exists_common_spectrum (hq : q.Prime) (hMq : M < q) {B : Finset (ZMod (q * M))} {m : ℕ}
    (hm : B.card = q * m) (hm0 : 0 < m) :
    ∃ Λ : Finset (ZMod M), ∀ A : Finset (ZMod (q * M)), ZMod.IsSpectralPair A B →
      ∀ j < q, ZMod.IsSpectralPair (voice A j) Λ ∧ (voice A j).card = m := by
  classical
  have hqM : q.Coprime M := (hq.coprime_iff_not_dvd).2 fun hd =>
    absurd (Nat.le_of_dvd (NeZero.pos M) hd) (by lia)
  have hlt : M < B.card := hm ▸ hMq.trans_le (Nat.le_mul_of_pos_right q hm0)
  -- the frequencies that no other one meets modulo `M`
  set E := B.filter fun b => ∀ c ∈ B, c.val % M = b.val % M → c = b with hE
  have hEcard : E.card ≤ M := by
    have := Finset.card_le_card_of_injOn (s := E) (t := Finset.range M) (fun b => b.val % M)
      (fun b _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (NeZero.pos M))))
      fun b hb c hc he => (Finset.mem_filter.1 hc).2 b (Finset.mem_filter.1 hb).1 he
    simpa using this
  obtain ⟨i, hi, hiE⟩ : ∃ i ∈ Finset.range q, i ∉ E.image fun b => b.val % q :=
    Finset.exists_mem_notMem_of_card_lt_card
      ((Finset.card_image_le.trans hEcard).trans_lt (by simpa using hMq))
  replace hi := Finset.mem_range.1 hi
  -- the class `i` of `B`, read modulo `M`
  let e : ZMod M → ZMod (q * M) := fun x => ((i + q * x.val : ℕ) : ZMod (q * M))
  have hev : ∀ x, (e x).val = i + q * x.val := fun x => val_interleave hi x
  have heinj : ∀ x y, (e x).val % M = (e y).val % M → x = y := fun x y hxy => by
    rw [hev, hev] at hxy
    have h1 : q * x.val ≡ q * y.val [MOD M] := Nat.ModEq.add_left_cancel' i hxy
    have h2 : x.val ≡ y.val [MOD M] := Nat.ModEq.cancel_left_of_coprime hqM.symm h1
    exact ZMod.val_injective M (by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt y.val_lt] at h2)
  set π := ZMod.castHom (dvd_mul_left M q) (ZMod M)
  have hπ : ∀ z : ZMod (q * M), (π z).val = z.val % M := fun z => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hπinj : Function.Injective fun x => π (e x) := fun x y hxy => heinj x y (by
    rw [← hπ, ← hπ]; exact congrArg ZMod.val hxy)
  refine ⟨(voice B i).image fun x => π (e x), fun A h j hj => ?_⟩
  have hvA : (voice A j).card = m := card_voice_eq_of_cyclotomic_dvd hq
    (cyclotomic_prime_dvd_of_lt hq hqM h.symm hlt) (h.card_eq.trans hm) hj
  have hvB : (voice B i).card = m := card_voice_eq_of_cyclotomic_dvd hq
    (cyclotomic_prime_dvd_of_lt hq hqM h (h.card_eq ▸ hlt)) hm hi
  refine ⟨?_, hvA⟩
  refine isSpectralPair_of_cyclotomic_dvd
    (by rw [Finset.card_image_of_injective _ hπinj, hvA, hvB]) ?_
  intro l hl l' hl' hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl'
  have hxB : e x ∈ B := (Finset.mem_filter.1 hx).2
  have hyB : e y ∈ B := (Finset.mem_filter.1 hy).2
  have hexy : e x ≠ e y := fun h0 => hne (by simp only [h0])
  -- another frequency `c` meets `e x` modulo `M`
  obtain ⟨c, hcB, hcM, hcx⟩ : ∃ c ∈ B, c.val % M = (e x).val % M ∧ c ≠ e x := by
    by_contra hcon
    push Not at hcon
    refine hiE (Finset.mem_image.2 ⟨e x, Finset.mem_filter.2 ⟨hxB, hcon⟩, ?_⟩)
    rw [hev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hq1 : q ∣ (e x - e y).val := (dvd_val_sub_iff (dvd_mul_right q M) _ _).2 (by
    rw [hev, hev, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left])
  have hq2 : ¬ q ∣ (c - e y).val := fun hd => hcx (by
    have h1 := (dvd_val_sub_iff (dvd_mul_right q M) _ _).1 hd
    have h2 := (dvd_val_sub_iff (dvd_mul_right q M) _ _).1 hq1
    have h3 : q ∣ (c - e x).val := (dvd_val_sub_iff (dvd_mul_right q M) _ _).2 (h1.trans h2.symm)
    have h4 : M ∣ (c - e x).val := (dvd_val_sub_iff (dvd_mul_left M q) _ _).2 hcM
    exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt
      (hqM.mul_dvd_of_dvd_of_dvd h3 h4) (c - e x).val_lt)))
  have hcy : c ≠ e y := fun h0 => hq2 (by rw [h0, sub_self, ZMod.val_zero]; exact dvd_zero q)
  have hπc : π c = π (e x) := ZMod.val_injective M (by rw [hπ, hπ, hcM])
  have hg : ∀ z w : ZMod (q * M), Nat.gcd (z - w).val M = Nat.gcd (π z - π w).val M :=
    fun z w => by rw [← map_sub, hπ, Nat.gcd_comm _ M, Nat.gcd_rec M, Nat.gcd_comm]
  set d := M / Nat.gcd (π (e x) - π (e y)).val M with hd
  have hd1 := cyclotomic_dvd_of_isSpectralPair h hxB hyB hexy
  rw [order_of_dvd hq hqM hq1, hg, ← hd] at hd1
  have hd2 := cyclotomic_dvd_of_isSpectralPair h hcB hyB hcy
  rw [order_of_not_dvd hq hqM hq2, hg, hπc, ← hd] at hd2
  have hdM : d ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hqd : ¬ q ∣ d := fun h0 => absurd (Nat.le_of_dvd (NeZero.pos M) (h0.trans hdM)) (by lia)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)
  have hd1' : 1 < d := by
    refine lt_of_le_of_ne hd0 fun h0 => hne ?_
    have h1 : Nat.gcd (π (e x) - π (e y)).val M = M := by
      have := Nat.div_mul_cancel (Nat.gcd_dvd_right (π (e x) - π (e y)).val M)
      rwa [← hd, ← h0, one_mul] at this
    exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt
      (h1.symm.dvd.trans (Nat.gcd_dvd_left _ _)) (ZMod.val_lt _)))
  refine cyclotomic_dvd_of_expand_dvd (p := q) (V := voice A) ?_ hj hd1'
  rw [interleave_voice hq.pos, cyclotomic_expand_eq_cyclotomic_mul hq hqd, mul_comm d q]
  have hirr := cyclotomic.irreducible (Nat.mul_pos hq.pos hd0)
  refine IsRelPrime.mul_dvd ((hirr.isRelPrime_iff_not_dvd).2 fun h0 => ?_) hd2 hd1
  exact hqd (cyclotomic_injective (eq_of_monic_of_associated (cyclotomic.monic _ ℤ)
    (cyclotomic.monic _ ℤ) (hirr.associated_of_dvd (cyclotomic.irreducible hd0) h0)) ▸
      dvd_mul_right q d)

end LargePrime

section CommonComplement

/-- A common complement of the voices, on the multiples of `q`, is a complement of the set. -/
theorem isTiling_interleave_of_voice {q M : ℕ} [NeZero M] [NeZero (q * M)] (hq : 0 < q)
    {A : Finset (ZMod (q * M))} {D : Finset (ZMod M)} (h : ∀ j < q, IsTiling (voice A j) D) :
    IsTiling A (D.image fun d => ((q * d.val : ℕ) : ZMod (q * M))) := by
  classical
  refine isTiling_of_forall_exists_add_eq (fun z => ?_) ?_
  · have hz : z.val % q < q := Nat.mod_lt _ hq
    obtain ⟨⟨x, d⟩, ⟨hxd, hsum⟩, -⟩ :=
      isTiling_iff_existsUnique.1 (h _ hz) ((z.val / q : ℕ) : ZMod M)
    obtain ⟨hx, hd⟩ := Finset.mem_product.1 hxd
    refine ⟨_, (Finset.mem_filter.1 hx).2, _, Finset.mem_image_of_mem _ hd, ?_⟩
    have h1 : x.val + d.val ≡ z.val / q [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hsum)
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((h1.mul_left' q).add_left (z.val % q))
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val] at h2
    refine Eq.trans ?_ h2
    push_cast
    ring
  · have h1 : A.card = ∑ j ∈ Finset.range q, (voice A j).card := by
      rw [← card_interleave, interleave_voice hq]
    calc A.card * _ ≤ A.card * D.card := Nat.mul_le_mul_left _ Finset.card_image_le
      _ = q * M := by
        rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun j hj =>
          (h j (Finset.mem_range.1 hj)).card_mul_card]
        simp
      _ ≤ q * M := le_rfl

/-- **From `M` to `q M`, for a prime `q > M`**: common complements pass from `ℤ/M` to `ℤ/qM`. -/
theorem HasCommonComplements.prime_mul_of_lt {q M : ℕ} (hq : q.Prime) (hMq : M < q)
    (hM : HasCommonComplements M) : HasCommonComplements (q * M) := by
  classical
  intro hqM0 Λ
  have : NeZero M := ⟨right_ne_zero_of_mul hqM0.out⟩
  have hqM : q.Coprime M := (hq.coprime_iff_not_dvd).2 fun hd =>
    absurd (Nat.le_of_dvd (NeZero.pos M) hd) (by lia)
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ
  · exact ⟨∅, fun A hA h => absurd h.card_eq (by simpa using hA.ne_empty)⟩
  by_cases hqΛ : q ∣ Λ.card
  · obtain ⟨m, hm⟩ := hqΛ
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hΛ.card_pos.ne' (by rw [hm, h0, mul_zero])
    obtain ⟨Λ', h'⟩ := exists_common_spectrum hq hMq hm hm0
    obtain ⟨D, hD⟩ := hM Λ'
    exact ⟨_, fun A _ h => isTiling_interleave_of_voice hq.pos fun j hj =>
      hD _ (Finset.card_pos.1 ((h' A h j hj).2.symm ▸ hm0)) (h' A h j hj).1⟩
  by_cases hq2 : q = 2
  · -- `q = 2`, `M = 1`
    have hM1 : M = 1 := by have := NeZero.pos M; lia
    refine hasCommonComplements_of_card_primeFactors_le_two ?_ Λ
    rw [hM1, mul_one, hq.primeFactors]
    simp
  · exact hM.hasCommonComplement_of_not_dvd_card (e := 1) (by rw [pow_one]) hq hq2 hqM hqΛ

/-- **Fuglede's conjecture on `q M` pulses**, for `M` with at most two prime factors and every
prime `q > M`. -/
theorem fugledeOnClock_prime_mul_of_lt {q M : ℕ} [NeZero (q * M)] (hq : q.Prime)
    (hM : M.primeFactors.card ≤ 2) (hMq : M < q) : FugledeOnClock (q * M) :=
  HasCommonComplements.fugledeOnClock
    (HasCommonComplements.prime_mul_of_lt hq hMq
      (hasCommonComplements_of_card_primeFactors_le_two hM))
    (mul_comm M q ▸ card_sq_primeFactors_mul_prime_le (right_ne_zero_of_mul (NeZero.ne (q * M)))
      hq hM)

/-- **Fuglede's conjecture on `72 q` pulses**, for every prime `q > 72`. -/
theorem fugledeOnClock_seventyTwo_mul_prime {q : ℕ} [NeZero (72 * q)] (hq : q.Prime)
    (h : 72 < q) : FugledeOnClock (72 * q) := by
  have : NeZero (q * 72) := ⟨mul_ne_zero hq.ne_zero (by norm_num)⟩
  exact (fugledeOnClock_prime_mul_of_lt hq
    (card_primeFactors_pow_mul_pow_le Nat.prime_two Nat.prime_three 3 2) h).of_eq (mul_comm q 72)

end CommonComplement

end TilingCanons
