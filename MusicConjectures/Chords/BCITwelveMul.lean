module

public import MusicConjectures.Chords.BCICyclicStepTwelve
public import MusicConjectures.Chords.BCICyclicStepThree
public import MusicConjectures.Chords.BCIOfCyclicStep
public import MusicConjectures.Chords.BCIPrimeSucc

/-!
# The cyclic step on 12 points, and BCI for `12 p` notes

`cyclicStep_twelve : CyclicStep 12`, with no hypothesis. A group `H` with a cycle of length 12 is
primitive (`exists_step_twelve_of_isPreprimitive`) or keeps a partition. In the second case
`exists_step_of_blocks` applies, with `succStep_three` for three blocks of four points.

`isBCI_four_mul_of_lt'` is `isBCI_four_mul_of_lt` with the condition on the prime 3 removed. It
gives **BCI for `12 p` notes, `p ≥ 13` prime** (`isBCI_twelve_mul`): 156, 204, 228, … notes.

`isBCI_four_mul_of_prime_pred` is `isBCI_of_prime_pred` (`BCIPrimeSucc.lean`) for a number of notes
`n = ℓ (ℓ + 1)` that is 4 times an odd squarefree number. It gives **132 = 11 · 12 notes**
(`isBCI_132`) and 380 = 19 · 20 notes (`isBCI_380`).
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm

/-- **The cyclic step on 12 points.** -/
theorem cyclicStep_twelve : CyclicStep 12 := by
  intro Y _ H c c' hc hc' ht ht' hf hf' ℓ hℓ hd hmax
  obtain rfl : ℓ = 3 := by
    refine le_antisymm ?_ (hmax 3 Nat.prime_three (by norm_num))
    rcases (Nat.Prime.dvd_mul hℓ).1 (show ℓ ∣ 2 ^ 2 * 3 from hd) with h | h
    · exact (Nat.le_of_dvd two_pos (hℓ.dvd_of_dvd_pow h)).trans (by norm_num)
    · exact Nat.le_of_dvd three_pos h
  have h : IsFullCycle 12 c := ⟨ht, hf⟩
  have h' : IsFullCycle 12 c' := ⟨ht', hf'⟩
  have : MulAction.IsPretransitive H Y := ⟨fun x y => by
    obtain ⟨k, hk⟩ := ht x y
    exact ⟨⟨c ^ k, zpow_mem hc k⟩, hk⟩⟩
  by_cases hP : MulAction.IsPreprimitive H Y
  · exact exists_step_twelve_of_isPreprimitive h h' hc hc'
  · obtain ⟨E, hE, hE1, hE2⟩ := exists_setoid_of_not_isPreprimitive hP
    exact exists_step_of_blocks Nat.prime_three succStep_three h h' hc hc' E hE hE1 hE2

/-- **BCI for `4 m` notes with no hypothesis**, `m` odd and squarefree, when each prime `ℓ ≥ 5` of
`m` is larger than each divisor of `4 m` whose primes are all below `ℓ`. -/
theorem isBCI_four_mul_of_lt' {m : ℕ} [NeZero (4 * m)] (hodd : Odd m) (hsq : Squarefree m)
    (hlt : ∀ ℓ k : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ * k ∣ 4 * m →
      (∀ q : ℕ, q.Prime → q ∣ k → q < ℓ) → k < ℓ) :
    IsBCI (4 * m) := by
  refine isBCI_four_mul_of_cyclicStep hodd hsq fun d hd hd1 hdp hd4 => ?_
  by_cases h5 : ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ d
  · -- the largest prime of `d` is at least 5
    refine cyclicStep_of_lt_sq fun ℓ hℓ hℓd hmax => ?_
    obtain ⟨ℓ0, h0, h05, h0d⟩ := h5
    have hℓ5 : 5 ≤ ℓ := h05.trans (hmax ℓ0 h0 h0d)
    obtain ⟨k, rfl⟩ := hℓd
    rw [sq]
    refine Nat.mul_lt_mul_of_pos_left (hlt ℓ k hℓ hℓ5 hd fun q hq hqk => ?_) hℓ.pos
    refine lt_of_le_of_ne (hmax q hq (hqk.mul_left ℓ)) ?_
    rintro rfl
    have h2 : q ≠ 2 := by omega
    have h1 : Nat.Coprime (q * q) (2 ^ 2) := Nat.Coprime.pow_right 2
      (Nat.Coprime.mul_left ((Nat.coprime_primes hq Nat.prime_two).2 h2)
        ((Nat.coprime_primes hq Nat.prime_two).2 h2))
    exact hq.not_isUnit (hsq q ((Nat.Coprime.dvd_mul_left h1).1
      ((Nat.mul_dvd_mul_left q hqk).trans hd)))
  · -- `d` divides 12
    push Not at h5
    have hdvd : d ∣ 12 := by
      have hsmall : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ m → q = 3 := fun q hq hqd hqm => by
        have h1 : q < 5 := not_le.1 fun h => h5 q hq h hqd
        have h2 := hq.two_le
        interval_cases q
        · exact absurd (even_iff_two_dvd.2 hqm) (Nat.not_even_iff_odd.2 hodd)
        · rfl
        · exact absurd hq (by norm_num)
      by_cases h3 : 3 ∣ m
      · obtain ⟨m', rfl⟩ := h3
        have hc : Nat.Coprime d m' := Nat.coprime_of_dvd fun q hq hqd hqm => by
          obtain rfl := hsmall q hq hqd (hqm.mul_left 3)
          exact Nat.prime_three.not_isUnit (hsq 3 (Nat.mul_dvd_mul_left 3 hqm))
        exact hc.dvd_of_dvd_mul_right (show d ∣ 4 * 3 * m' by rwa [mul_assoc])
      · have hc : Nat.Coprime d m := Nat.coprime_of_dvd fun q hq hqd hqm =>
          h3 (hsmall q hq hqd hqm ▸ hqm)
        exact (hc.dvd_of_dvd_mul_right hd).trans (by norm_num)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases d
    all_goals first
      | exact cyclicStep_twelve
      | exact cyclicStep_mul_of_lt (ℓ := 3) (e := 2) Nat.prime_three (by norm_num)
      | exact absurd rfl hd4
      | exact (hdp Nat.prime_two).elim
      | exact (hdp Nat.prime_three).elim
      | omega

/-- **BCI for `12 p` notes** with no hypothesis, `p ≥ 13` prime. -/
theorem isBCI_twelve_mul {p : ℕ} [NeZero (4 * (3 * p))] (hp : p.Prime) (h13 : 13 ≤ p) :
    IsBCI (4 * (3 * p)) := by
  have hc : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (by omega)
  refine isBCI_four_mul_of_lt' ((by decide : Odd 3).mul (hp.odd_of_ne_two (by omega)))
    ((Nat.squarefree_mul hc).2 ⟨Nat.prime_three.squarefree, hp.squarefree⟩)
    fun ℓ k hℓ h5 hd hk => ?_
  rw [← mul_assoc] at hd
  have hℓp : ℓ = p := by
    rcases (Nat.Prime.dvd_mul hℓ).1 ((dvd_mul_right ℓ k).trans hd) with h | h
    · exfalso
      have := Nat.le_of_dvd (by norm_num) h
      interval_cases ℓ <;> revert h hℓ <;> decide
    · exact (Nat.prime_dvd_prime_iff_eq hℓ hp).1 h
  subst hℓp
  have h1 : k ∣ 4 * 3 := Nat.dvd_of_mul_dvd_mul_left hℓ.pos (by rwa [mul_comm (4 * 3)] at hd)
  have := Nat.le_of_dvd (by norm_num) h1
  omega

/-- 156 notes. -/
theorem isBCI_156 : IsBCI 156 := isBCI_twelve_mul (p := 13) (by norm_num) le_rfl

/-! ### `n = ℓ (ℓ + 1)`, a multiple of 4 -/

/-- **BCI for `4 m = ℓ (ℓ + 1)` notes**, `m` odd and squarefree, `ℓ` an odd prime, `4 m - 1` prime
and `ℓ + 1` not a power of a prime, given the cyclic step for the divisors of `ℓ + 1`. -/
theorem isBCI_four_mul_of_prime_pred {ℓ m : ℕ} [NeZero (4 * m)] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (h2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ ℓ + 1 ∧ r ∣ ℓ + 1)
    (hnℓ : 4 * m = ℓ * (ℓ + 1)) (hodd : Odd m) (hsq : Squarefree m) (hn1 : (4 * m - 1).Prime)
    (hlow : ∀ d, d ∣ ℓ + 1 → CyclicStep d) : IsBCI (4 * m) := by
  have hℓt := hℓ.two_le
  -- the step for the proper divisors
  have hstep : ∀ d, d ∣ 4 * m → d ≠ 4 * m → CyclicStep d := by
    intro d hd hdn
    by_cases hℓd : ℓ ∣ d
    · obtain ⟨e, rfl⟩ := hℓd
      rw [hnℓ] at hd hdn
      obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left hℓ.pos hd
      have ht1 : t ≠ 1 := by rintro rfl; exact hdn (by rw [ht, mul_one])
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht
      have he : e * 2 ≤ e * t := Nat.mul_le_mul_left e (by omega)
      exact cyclicStep_mul_of_lt hℓ (by omega)
    · exact hlow d ((((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓd).symm).dvd_of_dvd_mul_left
        (hnℓ ▸ hd))
  refine isBCI_of_aperiodic fun d _ hd A B e hA hB he => ?_
  by_cases hdn : d = 4 * m
  swap
  · -- the proper divisors
    have key : IsBCI d := by
      by_cases h4 : 4 ∣ d
      · obtain ⟨a, rfl⟩ := h4
        have hem : a ∣ m := Nat.dvd_of_mul_dvd_mul_left four_pos hd
        refine isBCI_four_mul_of_cyclicStep (hodd.of_dvd_nat hem) (hsq.squarefree_of_dvd hem)
          fun d' hd' _ _ _ => hstep d' (hd'.trans hd) ?_
        rintro rfl
        exact hdn (Nat.dvd_antisymm hd hd')
      · refine isBCI_of_cyclicStep (squarefree_of_dvd_four_mul hodd hsq hd h4)
          fun d' hd' _ _ => hstep d' (hd'.trans hd) ?_
        rintro rfl
        exact h4 ((dvd_mul_right 4 m).trans hd')
    exact key A B he.nerveIso.1 he.nerveIso.2
  subst hdn
  obtain ⟨k, p, hL, hp, hmax, hcnt, h0, hpr, ⟨φ⟩⟩ := exists_coordinates_four_mul hodd hsq
  -- the last prime is `ℓ`
  have hℓm : ℓ ∣ m := by
    rcases (Nat.Prime.dvd_mul hℓ).1 (Dvd.intro _ hnℓ.symm) with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1
        (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 from h))) hℓ2
    · exact h
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    have h8 : cnt p (0 + 1) = 4 := (cnt_succ (p := p) 0).trans (by rw [h0]; simp [cnt])
    obtain rfl : m = 1 := by omega
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 hℓm))
  have hℓn : ℓ ∣ cnt p (k + 1) := hcnt ▸ hℓm.mul_left 4
  have hlast : p ⟨k + 1 - 1, by omega⟩ = ℓ := by
    have h7 : (p ⟨k + 1 - 1, by omega⟩).Prime := hpr _ (Fin.lt_def.2 (by simpa using hk))
    refine le_antisymm ?_ (hmax ⟨k + 1 - 1, by omega⟩ (by simpa using hk) ℓ hℓ hℓn)
    have hsucc := cnt_succ (p := p) ⟨k + 1 - 1, by omega⟩
    have h4 : p ⟨k + 1 - 1, by omega⟩ ∣ ℓ * (ℓ + 1) :=
      hnℓ ▸ hcnt ▸ (Dvd.intro_left _ hsucc.symm)
    rcases (Nat.Prime.dvd_mul h7).1 h4 with h5 | h5
    · exact Nat.le_of_dvd hℓ.pos h5
    · refine Nat.lt_succ_iff.1 (lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) h5) fun h6 => ?_)
      obtain ⟨q, r, hq, hr, hqr, hqd, hrd⟩ := h2
      rw [h6] at h7
      exact hqr (((Nat.prime_dvd_prime_iff_eq hq h7).1 hqd).trans
        ((Nat.prime_dvd_prime_iff_eq hr h7).1 hrd).symm)
  exact affineEquiv_of_prime_pred hℓ (succStep_of_two_primes hℓ h2) hnℓ hn1 hlow k.succ_pos hp
    (fun i hi => hpr i (Fin.lt_def.2 hi)) hmax hcnt hlast φ hA hB he

/-- 132 notes. -/
theorem isBCI_132 : IsBCI 132 := by
  refine isBCI_four_mul_of_prime_pred (ℓ := 11) (m := 33) (by norm_num) (by norm_num)
    ⟨2, 3, by norm_num⟩ (by norm_num) (by decide) ?_ (by norm_num) fun d hd => ?_
  · exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 11)).2
      ⟨Nat.prime_three.squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  · have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases d
    all_goals first
      | exact cyclicStep_twelve
      | exact cyclicStep_mul_of_lt (ℓ := 3) (e := 2) Nat.prime_three (by norm_num)
      | exact cyclicStep_prime_pow Nat.prime_two 0
      | exact cyclicStep_prime_pow Nat.prime_two 1
      | exact cyclicStep_prime_pow Nat.prime_two 2
      | exact cyclicStep_prime_pow Nat.prime_three 1
      | omega

/-- 380 notes. -/
theorem isBCI_380 : IsBCI 380 := by
  refine isBCI_four_mul_of_prime_pred (ℓ := 19) (m := 95) (by norm_num) (by norm_num)
    ⟨2, 5, by norm_num⟩ (by norm_num) (by decide) ?_ (by norm_num) fun d hd => ?_
  · exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 5 19)).2
      ⟨Nat.prime_five.squarefree, (by norm_num : Nat.Prime 19).squarefree⟩
  · have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases d
    all_goals first
      | exact cyclicStep_mul_of_lt (ℓ := 5) (e := 4) Nat.prime_five (by norm_num)
      | exact cyclicStep_mul_of_lt (ℓ := 5) (e := 2) Nat.prime_five (by norm_num)
      | exact cyclicStep_mul_of_lt (ℓ := 5) (e := 1) Nat.prime_five (by norm_num)
      | exact cyclicStep_prime_pow Nat.prime_two 0
      | exact cyclicStep_prime_pow Nat.prime_two 1
      | exact cyclicStep_prime_pow Nat.prime_two 2
      | omega

end OrbitCover.Squarefree
