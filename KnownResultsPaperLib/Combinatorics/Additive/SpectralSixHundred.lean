module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralNinety
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralPairCounts
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralFarkas

/-!
# Fuglede's conjecture on 600 pulses (reduction to 15 onsets)

On a pulse cycle of `600 = 2³ · 3 · 5²` pulses, a nonempty rhythm tiles if and only if it is
spectral (`TilingCanons.fugledeOnClock_sixHundred_of_fifteen`), given the 15-onset case.

To our knowledge, `600 = 2³ · 3 · 5²` is outside the cyclic-group families listed in
`notes/problems/fuglede-dim-1.md`.

**The proof**, by the number `k` of onsets of a spectral rhythm `A`:

1. `3 ∤ k` or `5 ∤ k`: that odd prime power is removed, leaving two primes (`ℤ/200` or `ℤ/24`),
   settled by `SpectralUnusedPrimePower.lean` and `SpectralTwoPrimes.lean`.
2. `24 ∣ k`, `75 ∣ k`, or `200 ∣ k`: the classes modulo that cofactor give (T1) and (T2)
   (`SpectralCofactorClasses.lean`).
3. `k = 45` or `k = 90`: erasing one base-5 digit (`SpectralTwoDigits.lean`) yields a spectral
   set of size `9` or `18` in `ℤ/24`, which tiles by `fugledeOnClock_twentyfour`, impossible since
   `9 ∤ 24` and `18 ∤ 24` (`not_card_eq_of_twoDigits_not_dvd`).
4. `k = 30` or `k = 60`: erasing one base-5 digit gives a spectral set of size `6` or `12` in
   `ℤ/24`, with common complement of size `4` (`complement_twentyFour_six`) or `2`
   (`complement_twentyFour_twelve`).
5. `k = 15`: left to `SpectralSixHundredFull.lean` (145 exact integer Farkas leaves).
-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial UnusedPrime UnusedPrimePow TwoDigits

private lemma gcd_neg_val_eq {M : ℕ} [NeZero M] (u : ZMod M) :
    Nat.gcd (-u).val M = Nat.gcd u.val M := by
  rw [ZMod.neg_val]
  split_ifs with h0
  · simp [h0]
  · have hv : u.val + (M - u.val) = M := Nat.add_sub_cancel' (ZMod.val_lt u).le
    have hsub : ∀ v w : ℕ, Nat.gcd w (v + w) = Nat.gcd v (v + w) := fun v w => by
      rw [Nat.gcd_add_self_right, add_comm v w, Nat.gcd_add_self_right, Nat.gcd_comm]
    have h := hsub u.val (M - u.val)
    rwa [hv] at h

/-- **The common complement in `ℤ/24`** of all sets of size 12 with a given spectrum `Y₀`:
one of `{0, 12}`, `{0, 6}`, or `{0, 3}`, choosing an order `d ∈ {2, 4, 8}` with `Φ_d ∤ Y₀`. -/
theorem complement_twentyFour_twelve (Y₀ : Finset (ZMod 24)) :
    ∃ D : Finset (ZMod 24), D.card * 12 = 24 ∧
      ∀ X : Finset (ZMod 24), ZMod.IsSpectralPair X Y₀ → X.card = 12 →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
  classical
  have htry : ∀ u : ZMod 24, u ≠ 0 →
      ¬ cyclotomic (24 / Nat.gcd u.val 24) ℤ ∣ setMaskPoly Y₀ →
      ∃ D : Finset (ZMod 24), D.card * 12 = 24 ∧
        ∀ X : Finset (ZMod 24), ZMod.IsSpectralPair X Y₀ → X.card = 12 →
          ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
    intro u hu hnd
    refine ⟨{0, u}, by rw [Finset.card_pair hu.symm], ?_⟩
    intro X hXY _ x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ heq
    by_contra hne
    have hdiff : d₁ - d₂ = u ∨ d₁ - d₂ = -u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
      rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
      · exfalso; exact hne (sub_eq_zero.1 (by simpa using heq))
      · right; simp
      · left; simp
      · exfalso; exact hne (sub_eq_zero.1 (by simpa using heq))
    have hdvd := cyclotomic_dvd_of_isSpectralPair hXY.symm hx₁ hx₂ hne
    rcases hdiff with h1 | h1
    · rw [heq, h1] at hdvd; exact hnd hdvd
    · rw [heq, h1, gcd_neg_val_eq] at hdvd; exact hnd hdvd
  by_cases h2 : cyclotomic 2 ℤ ∣ setMaskPoly Y₀
  · by_cases h4 : cyclotomic 4 ℤ ∣ setMaskPoly Y₀
    · by_cases h8 : cyclotomic 8 ℤ ∣ setMaskPoly Y₀
      · refine ⟨{0, 1}, by decide, ?_⟩
        intro X hXY hX
        exfalso
        have hY : Y₀.card = 12 := hXY.card_eq.symm.trans hX
        have hdvd := pow_card_levels_dvd (n := 24) (p := 2) (k := 3) Nat.prime_two (by norm_num) Y₀
        have h3 : 3 ≤ (levels 2 3 Y₀).card := by
          refine Finset.card_le_card (s := {1, 2, 3}) ?_ |> fun hc => by simpa using hc
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (by rcases hi with rfl | rfl | rfl <;> decide), ?_⟩
          rcases hi with rfl | rfl | rfl
          · exact h2
          · exact h4
          · exact h8
        have h8d : 8 ∣ 12 := by
          rw [← hY]
          exact (pow_dvd_pow 2 h3).trans hdvd
        norm_num at h8d
      · exact htry (3 : ZMod 24) (by decide)
          (by simpa [show 24 / Nat.gcd (3 : ZMod 24).val 24 = 8 by decide] using h8)
    · exact htry (6 : ZMod 24) (by decide)
        (by simpa [show 24 / Nat.gcd (6 : ZMod 24).val 24 = 4 by decide] using h4)
  · exact htry (12 : ZMod 24) (by decide)
      (by simpa [show 24 / Nat.gcd (12 : ZMod 24).val 24 = 2 by decide] using h2)

/-- **The common complement in `ℤ/24`** of all sets of size 6 with a given spectrum `Y₀`:
one of `{0, 6, 12, 18}`, `{0, 3, 12, 15}`, or `{0, 3, 6, 9}`, choosing two orders in `{2, 4, 8}`
that do not divide `setMaskPoly Y₀`. -/
theorem complement_twentyFour_six (Y₀ : Finset (ZMod 24)) :
    ∃ D : Finset (ZMod 24), D.card * 6 = 24 ∧
      ∀ X : Finset (ZMod 24), ZMod.IsSpectralPair X Y₀ → X.card = 6 →
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D, ∀ d₂ ∈ D, x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
  classical
  have htry : ∀ D : Finset (ZMod 24), D.card = 4 →
      (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → ¬ cyclotomic (24 / Nat.gcd (d₁ - d₂).val 24) ℤ ∣ setMaskPoly Y₀) →
      ∃ D' : Finset (ZMod 24), D'.card * 6 = 24 ∧
        ∀ X : Finset (ZMod 24), ZMod.IsSpectralPair X Y₀ → X.card = 6 →
          ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ d₁ ∈ D', ∀ d₂ ∈ D', x₁ - x₂ = d₁ - d₂ → x₁ = x₂ := by
    intro D hDc hnd
    refine ⟨D, by rw [hDc], ?_⟩
    intro X hXY _ x₁ hx₁ x₂ hx₂ d₁ hd₁ d₂ hd₂ heq
    by_contra hne
    have hdne : d₁ ≠ d₂ := fun hd => hne (sub_eq_zero.1 (by rw [heq, hd, sub_self]))
    have hdvd := cyclotomic_dvd_of_isSpectralPair hXY.symm hx₁ hx₂ hne
    rw [heq] at hdvd
    exact hnd d₁ hd₁ d₂ hd₂ hdne hdvd
  have hnot_two : ∀ {a b : ℕ}, a ∈ Finset.Icc 1 3 → b ∈ Finset.Icc 1 3 → a ≠ b →
      cyclotomic (2 ^ a) ℤ ∣ setMaskPoly Y₀ → cyclotomic (2 ^ b) ℤ ∣ setMaskPoly Y₀ →
      ∀ X : Finset (ZMod 24), ZMod.IsSpectralPair X Y₀ → X.card = 6 → False := by
    intro a b ha hb hab hda hdb X hXY hX
    have hY : Y₀.card = 6 := hXY.card_eq.symm.trans hX
    have hdvd := pow_card_levels_dvd (n := 24) (p := 2) (k := 3) Nat.prime_two (by norm_num) Y₀
    have hc2 : 2 ≤ (levels 2 3 Y₀).card := Finset.one_lt_card.2
      ⟨a, Finset.mem_filter.2 ⟨ha, hda⟩, b, Finset.mem_filter.2 ⟨hb, hdb⟩, hab⟩
    have h4d : 4 ∣ 6 := by
      rw [← hY]
      exact (pow_dvd_pow 2 hc2).trans hdvd
    norm_num at h4d
  by_cases h2 : cyclotomic 2 ℤ ∣ setMaskPoly Y₀
  · by_cases h4 : cyclotomic 4 ℤ ∣ setMaskPoly Y₀
    · refine ⟨{0, 1, 2, 3}, by decide, fun X hXY hX => ?_⟩
      exact (hnot_two (a := 1) (b := 2) (by decide) (by decide) (by decide) h2 h4 X hXY hX).elim
    · by_cases h8 : cyclotomic 8 ℤ ∣ setMaskPoly Y₀
      · refine ⟨{0, 1, 2, 3}, by decide, fun X hXY hX => ?_⟩
        exact (hnot_two (a := 1) (b := 3) (by decide) (by decide) (by decide) h2 h8 X hXY hX).elim
      · refine htry {0, 3, 6, 9} (by decide) ?_
        intro d₁ hd₁ d₂ hd₂ hdne
        have hord : 24 / Nat.gcd (d₁ - d₂).val 24 = 4 ∨ 24 / Nat.gcd (d₁ - d₂).val 24 = 8 := by
          revert d₁ d₂ hd₁ hd₂ hdne; decide +kernel
        rcases hord with h | h <;> rw [h] <;> assumption
  · by_cases h4 : cyclotomic 4 ℤ ∣ setMaskPoly Y₀
    · by_cases h8 : cyclotomic 8 ℤ ∣ setMaskPoly Y₀
      · refine ⟨{0, 1, 2, 3}, by decide, fun X hXY hX => ?_⟩
        exact (hnot_two (a := 2) (b := 3) (by decide) (by decide) (by decide) h4 h8 X hXY hX).elim
      · refine htry {0, 3, 12, 15} (by decide) ?_
        intro d₁ hd₁ d₂ hd₂ hdne
        have hord : 24 / Nat.gcd (d₁ - d₂).val 24 = 2 ∨ 24 / Nat.gcd (d₁ - d₂).val 24 = 8 := by
          revert d₁ d₂ hd₁ hd₂ hdne; decide +kernel
        rcases hord with h | h <;> rw [h] <;> assumption
    · refine htry {0, 6, 12, 18} (by decide) ?_
      intro d₁ hd₁ d₂ hd₂ hdne
      have hord : 24 / Nat.gcd (d₁ - d₂).val 24 = 2 ∨ 24 / Nat.gcd (d₁ - d₂).val 24 = 4 := by
        revert d₁ d₂ hd₁ hd₂ hdne; decide +kernel
      rcases hord with h | h <;> rw [h] <;> assumption

/-- **Two-digit size obstruction.** If `A` is spectral of size `p c` in `ℤ/p² b` (`p` odd,
`p ∤ c`, `b < p c`) and `FugledeOnClock b` holds, then `c ∣ b`. -/
theorem card_dvd_of_twoDigits {N p b c : ℕ} [NeZero N] [hp : Fact p.Prime] [NeZero b]
    (hN : N = p ^ (1 + 1) * b) (hpb : p.Coprime b) (hp2 : p ≠ 2)
    {A B : Finset (ZMod N)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = p * c) (hc : ¬ p ∣ c) (hb : b < p * c)
    (hFug : FugledeOnClock b) : c ∣ b := by
  subst hN
  classical
  have hB : B.card = p * c := by rw [← h.card_eq, hA]
  set z := modP (p ^ (1 + 1)) b
  set x := modB (p ^ (1 + 1)) b
  set w : ZMod (p ^ (1 + 1) * b) → ZMod (p ^ (1 + 1)) := fun t =>
    modP (p ^ (1 + 1)) b t * (invB p (1 + 1) b : ZMod (p ^ (1 + 1)))
  set y : ZMod (p ^ (1 + 1) * b) → ZMod b := fun t =>
    modB (p ^ (1 + 1)) b t * (invP (p ^ (1 + 1)) b : ZMod b)
  have hrow : RowOrth A B x y (1 + 1) z w := rowOrth_coords hpb fun s hs s' hs' hne =>
    h.symm.sum_stdAddChar_sub_eq_zero hs hs' hne
  have hcol : RowOrth B A y x (1 + 1) w z := rowOrth_coords' hpb fun s hs s' hs' hne =>
    h.sum_stdAddChar_sub_eq_zero hs hs' hne
  have hρ : ∀ α < p, (((α : ℕ) : ZMod (p ^ (1 + 1)))).val % p = α := fun α hα => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hα (Nat.le_self_pow (by norm_num) p)),
      Nat.mod_eq_of_lt hα]
  have hclose : ∀ {X : Finset (ZMod b)} {Y : Finset (ZMod b)},
      X.card = c → ZMod.IsSpectralPair X Y → c ∣ b := by
    intro X Y hXc hXY
    have hc_pos : 0 < c := by
      by_contra h0
      have : c = 0 := by omega
      subst this; exact absurd hb (by simp)
    have hne : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨T, hT⟩ := (hFug X hne).2 ((isSpectral_iff_zmod_isSpectral X).2 (ZMod.isSpectral_iff.2 ⟨Y, hXY⟩))
    have hmul : X.card * T.card = b := by
      have := Fintype.card_of_bijective hT
      simpa [ZMod.card] using this
    exact ⟨T.card, by rw [← hXc]; exact hmul.symm⟩
  by_cases hpB : PureOne B w
  · obtain ⟨hcA, hcB, hrow'⟩ := erasure hrow hcol hA hB hc hb hp2 hpB hρ hp.out.pos
    obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 hcA hcB hc hrow'
    exact hclose (by rw [Finset.card_image_of_injOn hinj, hcA]) hsp
  · have hpA : PureOne A z := (pureOne_iff_not_pureOne hrow hcol hA hB hc hb).2 hpB
    obtain ⟨hcB, hcA, hrow'⟩ := erasure hcol hrow hB hA hc hb hp2 hpA hρ hp.out.pos
    obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 hcB hcA hc hrow'
    exact hclose (by rw [Finset.card_image_of_injOn hinj, hcB]) hsp

theorem primeFactors_sixHundred : Nat.primeFactors 600 = {2, 3, 5} := by decide +kernel

/-- **30 onsets on 600 pulses.** -/
theorem exists_isTiling_of_card_eq_thirty_600 {A B : Finset (ZMod 600)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 30) : ∃ C, IsTiling A C := by
  have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact exists_isTiling_of_twoDigits_of_eq (p := 5) (b := 2 ^ 3 * 3) (c := 6) (by norm_num)
    (by norm_num) (by norm_num) h (by lia) (by norm_num) (by norm_num) complement_twentyFour_six

/-- **60 onsets on 600 pulses.** -/
theorem exists_isTiling_of_card_eq_sixty_600 {A B : Finset (ZMod 600)} (h : ZMod.IsSpectralPair A B)
    (hA : A.card = 60) : ∃ C, IsTiling A C := by
  have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact exists_isTiling_of_twoDigits_of_eq (p := 5) (b := 2 ^ 3 * 3) (c := 12) (by norm_num)
    (by norm_num) (by norm_num) h (by lia) (by norm_num) (by norm_num) complement_twentyFour_twelve

/-- **Fuglede's conjecture on 600 pulses**, given the 15-onset case. -/
theorem fugledeOnClock_sixHundred_of_fifteen
    (hfifteen : ∀ {A B : Finset (ZMod 600)}, ZMod.IsSpectralPair A B → A.card = 15 → ∃ C, IsTiling A C) :
    FugledeOnClock 600 := by
  intro A hA
  constructor
  · rintro ⟨B, hB⟩
    exact (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two
      (by rw [primeFactors_sixHundred]; decide) hB).1
  · intro hs
    obtain ⟨B, h⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
    have hk : A.card ≤ 600 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
    by_cases h3 : 3 ∣ A.card
    swap
    · have : NeZero (2 ^ 3 * 5 ^ 2) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 3) (e := 1) (b := 2 ^ 3 * 5 ^ 2) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h3
    by_cases h5 : 5 ∣ A.card
    swap
    · have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
      exact exists_isTiling_of_not_dvd_card_pow (p := 5) (e := 2) (b := 2 ^ 3 * 3) (by norm_num)
        Nat.prime_five (by norm_num) (by norm_num) (fugledeOnClock_of_card_primeFactors_le_two
          (by decide +kernel)) hA h h5
    by_cases h24 : 24 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 5) (k := 2) (r := 24) (by norm_num)
        Nat.prime_five (by norm_num) (by norm_num) hA h h24
    by_cases h75 : 75 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 2) (k := 3) (r := 75) (by norm_num)
        Nat.prime_two (by norm_num) (by norm_num) hA h h75
    by_cases h200 : 200 ∣ A.card
    · exact exists_isTiling_of_dvd_card_of_eq (p := 3) (k := 1) (r := 200) (by norm_num)
        Nat.prime_three (by norm_num) (by norm_num) hA h h200
    have hpos := hA.card_pos
    have h15 : 15 ∣ A.card := (show Nat.Coprime 3 5 by norm_num).mul_dvd_of_dvd_of_dvd h3 h5
    obtain ⟨m, hm⟩ := h15
    have h25A : ¬ 25 ∣ A.card := fun h25 => h75 ((show Nat.Coprime 3 25 by norm_num).mul_dvd_of_dvd_of_dvd h3 h25)
    have h5m : ¬ 5 ∣ m := fun ⟨u, hu⟩ => h25A ⟨3 * u, by rw [hm, hu]; ring⟩
    have h8m : ¬ 8 ∣ m := fun ⟨u, hu⟩ => h24 ⟨5 * u, by rw [hm, hu]; ring⟩
    have h120 : A.card ≤ 120 := by
      have h4 := card_eq_sum_class_of_dvd (show 24 ∣ 600 by norm_num) B
      have h6 : ∀ y ∈ Finset.range 24, (B.filter fun b => b.val % 24 = y).card ≤ 5 := by
        intro y _
        refine (card_class_le (p := 5) (k := 2) (r := 24) Nat.prime_five (by norm_num)
          (by norm_num) h y).trans ?_
        have h7 := pow_card_levels_dvd (n := 600) (k := 2) Nat.prime_five (by norm_num) A
        by_contra h8
        have h10 : 2 ≤ (levels 5 2 A).card := by
          by_contra h11
          exact h8 ((Nat.pow_le_pow_right (by norm_num) (by lia : _ ≤ 1)).trans (by norm_num))
        exact h25A ((pow_dvd_pow 5 h10).trans h7)
      rw [h.card_eq, h4]
      exact (Finset.sum_le_sum h6).trans (by simp)
    have hm8_le : m ≤ 8 := by lia
    have hodd_le : ¬ 2 ∣ m → m ≤ 5 := by
      intro h2m
      have h2A : ¬ 2 ∣ A.card := by
        rw [hm]; intro hd; rcases Nat.prime_two.dvd_mul.1 hd with h' | h' <;> omega
      have h75le := card_le_of_not_dvd (p := 2) (k := 3) (r := 75) (by norm_num) Nat.prime_two
        (by norm_num) (by norm_num) h h2A
      rw [← h.card_eq, hm] at h75le
      omega
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
      by_cases h2m : 2 ∣ m
      · obtain ⟨t, rfl⟩ := h2m; omega
      · have := hodd_le h2m; omega
    have hno_c : ∀ c, A.card = 5 * c → ¬ 5 ∣ c → 24 < 5 * c → ¬ c ∣ 24 → False := by
      intro c hc hnc hlt hnd
      have : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
      have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      have hd := card_dvd_of_twoDigits (N := 600) (p := 5) (b := 2 ^ 3 * 3) (c := c)
        (by norm_num) (by norm_num) (by norm_num) h hc hnc (by norm_num; exact hlt)
        (fugledeOnClock_of_card_primeFactors_le_two (by decide +kernel))
      exact hnd hd
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hfifteen h (by lia)
    · exact exists_isTiling_of_card_eq_thirty_600 h (by lia)
    · exact (hno_c 9 (by lia) (by norm_num) (by norm_num) (by norm_num)).elim
    · exact exists_isTiling_of_card_eq_sixty_600 h (by lia)
    · exact (hno_c 18 (by lia) (by norm_num) (by norm_num) (by norm_num)).elim

end TilingCanons
