module

public import MusicConjectures.Chords.BCICyclicStepSylow
public import MusicConjectures.Chords.BCISmall
public import MusicConjectures.Chords.BCISlides

/-!
# BCI for `4 m` notes, and the whole conjecture, from the cyclic step

`isBCI_four_mul_of_cyclicStep`: for `m` odd and squarefree, `ZMod (4 m)` is a BCI note clock, given
`CyclicStep d` (`BCICyclicStep.lean`) for the divisors `d` of `4 m` other than 1, 4 and the primes.

With the squarefree case (`isBCI_of_cyclicStep`), the case of 9 notes and the "only if" half
(`bciNoteClockConjecture_iff`), it gives `bciNoteClockConjecture_of_cyclicStep`: the **whole
conjecture** `BCINoteClockConjecture`, given `CyclicStep`. This is **conditional**: `CyclicStep` is
a hypothesis, a statement on two regular cyclic groups of permutations with no chord in it.

`isBCI_four_mul_of_lt` has no hypothesis left: it is the case where each odd prime `ℓ` of `m` is
larger than any divisor of `4 m` made of smaller primes, by `cyclicStep_of_lt_sq`. For two odd
primes `p < q` this asks for `5 ≤ p` and `4 p < q` (`isBCI_four_mul_mul`): 460 notes is the first
case.

The coordinates are those of the squarefree case with one more level, of size 4, put first
(`exists_coordinates_four_mul`). Paper proof: `notes/problems/bci-4m.md`.
-/

@[expose] public section

namespace OrbitCover.Squarefree

/-- Coordinates for `4 m` notes, `m` odd and squarefree: 4, then the primes of `m` in increasing
order. -/
theorem exists_coordinates_four_mul {m : ℕ} (hodd : Odd m) (hsq : Squarefree m) :
    ∃ (k : ℕ) (p : Fin (k + 1) → ℕ), LevelSizes p ∧ Coprimes p ∧
      (∀ l : Fin (k + 1), 0 < l.val → ∀ q : ℕ, q.Prime → q ∣ cnt p (l + 1) → q ≤ p l) ∧
      cnt p (k + 1) = 4 * m ∧ p 0 = 4 ∧ (∀ i, 0 < i → (p i).Prime) ∧
      Nonempty (ZMod (4 * m) ≃+* Pt p) := by
  obtain ⟨k, p, hpr, hmono, hcnt, -⟩ := exists_coordinates hsq
  have hprod : ∏ i, p i = m := by rw [← hcnt, cnt]; congr 1; ext i; simp
  have hodd' : ∀ i, (p i).Prime ∧ Odd (p i) := fun i =>
    ⟨hpr i, hodd.of_dvd_nat (hprod ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i))⟩
  have h4 : ∀ i, Nat.Coprime 4 (p i) := fun i =>
    Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 (hodd' i).2)
  let P : Fin (k + 1) → ℕ := Fin.cons 4 p
  have hP : Coprimes P := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact h4 j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (h4 i).symm
      | succ j =>
        exact (Nat.coprime_primes (hpr i) (hpr j)).2 fun h =>
          hij (congrArg Fin.succ (hmono.injective h))
  have hPprod : ∏ i, P i = 4 * m := by rw [Fin.prod_univ_succ, ← hprod]; rfl
  refine ⟨k, P, ⟨fun i => ?_⟩, hP, fun l hl q hq hqd => ?_, ?_, rfl, fun i hi => ?_,
    ⟨(ZMod.ringEquivCongr hPprod.symm).trans (ZMod.prodEquivPi P fun _ _ => @hP _ _)⟩⟩
  · induction i using Fin.cases with
    | zero => exact .inr ⟨rfl, rfl⟩
    | succ i => exact .inl (hpr i)
  · obtain ⟨j, hj, hqj⟩ := (Prime.dvd_finsetProd_iff hq.prime P).1 hqd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    induction l using Fin.cases with
    | zero => exact absurd hl (lt_irrefl _)
    | succ l =>
      induction j using Fin.cases with
      | zero =>
        exact (Nat.le_of_dvd two_pos (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hqj))).trans
          (hpr l).two_le
      | succ j =>
        change q ≤ p l
        rw [(Nat.prime_dvd_prime_iff_eq hq (hpr j)).1 hqj]
        refine hmono.monotone (Fin.le_def.2 ?_)
        simp only [Fin.val_succ] at hj
        omega
  · rw [← hPprod, cnt]; congr 1; ext i; simp; omega
  · induction i using Fin.cases with
    | zero => exact absurd hi (lt_irrefl _)
    | succ i => exact hpr i

/-- **The normal form** for `4 m` notes, `m` odd and squarefree, from the step on dihedral groups
for the multiples of 4 only. -/
theorem normalForm_four_mul {m : ℕ} [NeZero (4 * m)] (hodd : Odd m) (hsq : Squarefree m)
    (hstep : ∀ d, d ∣ m → 1 < d → DihedralStep (4 * d)) : NormalForm (4 * m) := by
  obtain ⟨k, p, hL, hp, hmax, hcnt, h0, hpr, ⟨φ⟩⟩ := exists_coordinates_four_mul hodd hsq
  refine normalForm_of_coordinates k.succ_pos hp hmax φ fun i hi hi1 => ?_
  have h4 : 4 * p ⟨1, by omega⟩ ∣ cnt p i := by
    have e : ({0, ⟨1, by omega⟩} : Finset (Fin (k + 1))) ⊆
        Finset.univ.filter fun j : Fin (k + 1) => j.val < i := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp <;> omega
    have h1 := Finset.prod_dvd_prod_of_subset _ _ p e
    rwa [Finset.prod_pair (by simp [Fin.ext_iff]), h0] at h1
  obtain ⟨d, hd⟩ := (dvd_mul_right 4 _).trans h4
  have hpd : p ⟨1, by omega⟩ ∣ d := Nat.dvd_of_mul_dvd_mul_left four_pos (hd ▸ h4)
  have hdm : d ∣ m := Nat.dvd_of_mul_dvd_mul_left four_pos (hd ▸ hcnt ▸ cnt_dvd hi)
  rw [hd]
  exact hstep d hdm ((hpr _ (Fin.lt_def.2 (by simp))).one_lt.trans_le
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdm hodd.pos) hpd))

/-- A divisor of `4 m`, `m` odd and squarefree, is a multiple of 4 or squarefree. -/
theorem squarefree_of_dvd_four_mul {m d : ℕ} (hodd : Odd m) (hsq : Squarefree m) (hd : d ∣ 4 * m)
    (h4 : ¬ 4 ∣ d) : Squarefree d := by
  have h2 : d ∣ 2 * m := by
    rcases Nat.even_or_odd' d with ⟨e, rfl | he⟩
    · refine Nat.mul_dvd_mul_left 2 ?_
      have h3 : e ∣ 2 * m := Nat.dvd_of_mul_dvd_mul_left two_pos (by convert hd using 1; ring)
      refine (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 ?_)).1 h3
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨e, rfl⟩
      exact h4 ⟨e, by ring⟩
    · have h3 : Nat.Coprime d (2 ^ 2) :=
        Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 ⟨e, he⟩)
      exact ((Nat.Coprime.dvd_mul_left h3).1 hd).mul_left 2
  exact ((Nat.squarefree_mul (Nat.coprime_two_left.2 hodd)).2
    ⟨Nat.prime_two.squarefree, hsq⟩).squarefree_of_dvd h2

/-- **BCI for `4 m` notes**, `m` odd and squarefree (conditional): given the step on regular
dihedral groups of order `2 d` for the divisors `d` of `4 m` other than 1, 4 and the primes. -/
theorem isBCI_four_mul_of_dihedralStep {m : ℕ} [NeZero (4 * m)] (hodd : Odd m)
    (hsq : Squarefree m) (hstep : ∀ d, d ∣ 4 * m → 1 < d → ¬ d.Prime → d ≠ 4 → DihedralStep d) :
    IsBCI (4 * m) := by
  refine isBCI_of_normalForm fun d _ hd => ?_
  by_cases h4 : 4 ∣ d
  · obtain ⟨e, rfl⟩ := h4
    have he : e ∣ m := Nat.dvd_of_mul_dvd_mul_left four_pos hd
    refine .inl (normalForm_four_mul (hodd.of_dvd_nat he) (hsq.squarefree_of_dvd he)
      fun d' hd' h1 => hstep _ ((Nat.mul_dvd_mul_left 4 hd').trans hd) (by omega) (fun hP => ?_)
        (by omega))
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hP).1 (dvd_mul_of_dvd_left (by norm_num) d')
    omega
  · -- the other divisors are squarefree
    have h5 : Squarefree d := squarefree_of_dvd_four_mul hodd hsq hd h4
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · exact .inl (normalForm_of_squarefree h1 h5 fun d' hd' h6 h7 _ =>
        hstep d' (hd'.trans hd) h6 h7 fun h8 => h4 (h8 ▸ hd'))
    · obtain rfl : d = 1 := le_antisymm h1 (Nat.pos_of_ne_zero (NeZero.ne d))
      exact .inr isBCI_one

/-- **BCI for `4 m` notes**, `m` odd and squarefree (conditional): the only hypothesis is the cyclic
step for the divisors of `4 m` other than 1, 4 and the primes. -/
theorem isBCI_four_mul_of_cyclicStep {m : ℕ} [NeZero (4 * m)] (hodd : Odd m) (hsq : Squarefree m)
    (hstep : ∀ d, d ∣ 4 * m → 1 < d → ¬ d.Prime → d ≠ 4 → CyclicStep d) : IsBCI (4 * m) :=
  isBCI_four_mul_of_dihedralStep hodd hsq fun d h1 h2 h3 h4 =>
    dihedralStep_of_cyclicStep (hstep d h1 h2 h3 h4)

/-- **The whole conjecture from the cyclic step** (conditional): `ZMod n` is a BCI note clock
exactly for `n = 9` and `n = k, 2 k, 4 k` with `k` odd and squarefree, given `CyclicStep d` for the
numbers `d` that are squarefree, or 4 times an odd squarefree number, and neither 1, nor 4, nor
prime. -/
theorem bciNoteClockConjecture_of_cyclicStep
    (hstep : ∀ d k, Odd k → Squarefree k → d ∣ 4 * k → 1 < d → ¬ d.Prime → d ≠ 4 → CyclicStep d) :
    BCINoteClockConjecture := by
  refine bciNoteClockConjecture_iff.2 fun n _ hn => ?_
  have hsqf : ∀ k, Odd k → Squarefree k → ∀ n, n ∣ 2 * k → [NeZero n] → IsBCI n := by
    intro k hk hsq n hnk _
    have h1 : Squarefree n := ((Nat.squarefree_mul (Nat.coprime_two_left.2 hk)).2
      ⟨Nat.prime_two.squarefree, hsq⟩).squarefree_of_dvd hnk
    refine isBCI_of_cyclicStep h1 fun d hd h2 h3 => hstep d k hk hsq
      ((hd.trans hnk).trans (Nat.mul_dvd_mul_right (by norm_num) k)) h2 h3 ?_
    rintro rfl
    exact absurd (h1 2 hd) (by norm_num)
  rcases hn with rfl | ⟨k, hk, hsq, rfl | rfl | rfl⟩
  · convert isBCI_nine
  · exact hsqf _ hk hsq _ (dvd_mul_left _ 2)
  · exact hsqf k hk hsq _ dvd_rfl
  · exact isBCI_four_mul_of_cyclicStep hk hsq fun d => hstep d k hk hsq

/-! ### With no hypothesis -/

/-- **BCI for `4 m` notes with no hypothesis**, `m` odd and squarefree, when each odd prime `ℓ` of
`m` is larger than each divisor of `4 m` whose primes are all below `ℓ`. -/
theorem isBCI_four_mul_of_lt {m : ℕ} [NeZero (4 * m)] (hodd : Odd m) (hsq : Squarefree m)
    (hlt : ∀ ℓ k : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ * k ∣ 4 * m →
      (∀ q : ℕ, q.Prime → q ∣ k → q < ℓ) → k < ℓ) :
    IsBCI (4 * m) := by
  refine isBCI_four_mul_of_cyclicStep hodd hsq fun d hd hd1 hdp hd4 =>
    cyclicStep_of_lt_sq fun ℓ hℓ hℓd hmax => ?_
  obtain ⟨k, rfl⟩ := hℓd
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    -- then `2 k` is a power of 2 that divides `4 m`
    have h1 : (2 * k).Coprime m := by
      refine Nat.Coprime.symm (Nat.Coprime.of_dvd_right (dvd_refl _) ?_)
      refine Nat.coprime_of_dvd fun q hq hqm hqk => ?_
      obtain rfl : q = 2 := le_antisymm (hmax q hq hqk) hq.two_le
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hqm)
    have h2 : 2 * k ∣ 4 := h1.dvd_of_dvd_mul_right hd
    have h3 : k ≤ 2 := by have := Nat.le_of_dvd four_pos h2; omega
    interval_cases k
    · omega
    · exact hdp Nat.prime_two
    · exact hd4 rfl
  rw [sq]
  refine Nat.mul_lt_mul_of_pos_left (hlt ℓ k hℓ hℓ2 hd fun q hq hqk => ?_) hℓ.pos
  refine lt_of_le_of_ne (hmax q hq (hqk.mul_left ℓ)) ?_
  rintro rfl
  have h1 : Nat.Coprime (q * q) (2 ^ 2) := Nat.Coprime.pow_right 2
    (Nat.Coprime.mul_left ((Nat.coprime_primes hq Nat.prime_two).2 hℓ2)
      ((Nat.coprime_primes hq Nat.prime_two).2 hℓ2))
  exact hq.not_isUnit (hsq q ((Nat.Coprime.dvd_mul_left h1).1
    ((Nat.mul_dvd_mul_left q hqk).trans hd)))

/-- **BCI for `4 p q` notes** with no hypothesis, for primes `p ≥ 5` and `q > 4 p`. -/
theorem isBCI_four_mul_mul {p q : ℕ} [NeZero (4 * (p * q))] (hp : p.Prime) (hq : q.Prime)
    (h5 : 5 ≤ p) (hpq : 4 * p < q) : IsBCI (4 * (p * q)) := by
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).2 (by omega)
  refine isBCI_four_mul_of_lt ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)))
    ((Nat.squarefree_mul hc).2 ⟨hp.squarefree, hq.squarefree⟩) fun ℓ k hℓ hℓ2 hd hk => ?_
  have hco : ∀ s : ℕ, s.Prime → ℓ ≤ s → k.Coprime s := fun s hs hle =>
    ((Nat.Prime.coprime_iff_not_dvd hs).2 fun h => (hk s hs h).not_ge hle).symm
  have hkd : k ∣ 4 * (p * q) := (dvd_mul_left k ℓ).trans hd
  rcases (Nat.Prime.dvd_mul hℓ).1 ((dvd_mul_right ℓ k).trans hd) with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1
      (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 from h))) hℓ2
  · rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hp).1 h
      have h1 := ((hco ℓ hℓ le_rfl).mul_right (hco q hq (by omega))).dvd_of_dvd_mul_right hkd
      have := Nat.le_of_dvd four_pos h1
      omega
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hq).1 h
      rw [← mul_assoc] at hkd
      have := Nat.le_of_dvd (by omega) ((hco ℓ hℓ le_rfl).dvd_of_dvd_mul_right hkd)
      omega

/-- 460 notes. -/
theorem isBCI_460 : IsBCI 460 :=
  isBCI_four_mul_mul (p := 5) (q := 23) (by norm_num) (by norm_num) le_rfl (by norm_num)

end OrbitCover.Squarefree
