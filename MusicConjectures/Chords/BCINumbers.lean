module

public import MusicConjectures.Chords.BCIBlockStepFifteen
public import MusicConjectures.Chords.BCICyclicStepTwelve
public import MusicConjectures.Chords.BCIOfCyclicStep
public import MusicConjectures.Chords.BCIPrimitive
public import KnownResultsPaperLib.Combinatorics.Additive.CyclicDifferenceSetsTwo
public import Mathlib.Algebra.IsPrimePow

/-!
# The BCI note clocks proved so far

Two theorems, with no hypothesis left, give all the numbers of notes but 9 (`isBCI_nine`), 60 and
140 (`BCIFourPQ.lean`), and 210 (`BCITwoTen.lean`). Together these are all the numbers of the
conjecture up to 300.

**Separated primes** (`isBCI_of_separatedPrimes`). Let `n` be `k`, `2 k` or `4 k`, `k` odd and
squarefree, such that each prime `ℓ ≥ 5` of `n` is larger than each divisor of `n` made of smaller
primes (`SeparatedPrimes n`). Then `ZMod n` is a BCI note clock: the cyclic step holds for each
divisor, by Sylow's theorem (`cyclicStep_mul_of_lt`) and `cyclicStep_twelve`. This holds for the
divisors of 12, and it passes from `n` to `n q` for a prime `q ≥ 5` larger than `n`. So it gives:
`p`, `2 p`, `4 p` and `p q` notes for all primes `p ≠ q`; `p q r` notes when `p q < r`; `4 p q`
notes when `5 ≤ p` and `4 p < q`; `12 p` notes when `12 < p`.

**`ℓ` blocks of `m` points** (`isBCI_of_blockStep`). Let `n = ℓ m`, with `ℓ ≥ 5` the largest prime
of `n`, larger than the divisors of `m` other than `m`, and `m` with separated
primes. A primitive group of symmetries of a web comes from a difference set
(`exists_isDifferenceSet`); when two of them with the same numbers are always affine images of each
other, or trivial (`AffineDifferenceSets`), either the two chords are such images or the group keeps
a partition, and the step comes from the group of the blocks (`BlockStep ℓ m`, `BCIBlockStep.lean`).
It gives 30, 70, 84, 132, 154, 165, 182, 195, 220, 231, 260, 273, 286 and 380 notes, with
`ℓ < m < 2 ℓ` (`isBCI_of_lt_two_mul`), and 105 notes, with 7 blocks of 15 points. On 273 notes there
are nontrivial difference sets, of 17 and 256 notes, and they are treated by
`affineDifferenceSets_273`.

What was known: `p` notes (L. Babai, Acta Math. Acad. Sci. Hungar. 29 (1977), 329–336; M. Arezoomand
and B. Taeri, Acta Math. Sin. (Engl. Ser.) 31 (2015), 715–730, Corollary 4.9, p. 728), `2 p` notes
(A. Sattari, M. Arezoomand and M. A. Iranmanesh, arXiv:2003.06624, Theorem 5, p. 8), and, through
the dihedral groups, the odd squarefree numbers (I. Kovács and G. Somlai, arXiv:2509.02778,
Theorem 1.3, p. 2).
-/

@[expose] public section

namespace OrbitCover

open Finset OrbitCover.Squarefree ZMod

namespace Squarefree

/-! ### Separated primes -/

/-- `n` is `k`, `2 k` or `4 k` with `k` odd and squarefree, and each prime `ℓ ≥ 5` of `n` is larger
than each divisor of `n / ℓ` whose primes are all below `ℓ`. -/
structure SeparatedPrimes (n : ℕ) : Prop where
  almost : AlmostSquarefree n
  lt : ∀ ℓ m : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ * m ∣ n → (∀ q : ℕ, q.Prime → q ∣ m → q < ℓ) → m < ℓ

theorem AlmostSquarefree.mul_prime {n q : ℕ} (h : AlmostSquarefree n) (hq : q.Prime) (h2 : q ≠ 2)
    (hqn : ¬ q ∣ n) : AlmostSquarefree (n * q) := by
  have hc : ∀ s : ℕ, s.Prime → s ≠ q → s.Coprime q := fun s hs h => (Nat.coprime_primes hs hq).2 h
  refine ⟨fun h8 => h.1 ?_, fun s hs hs2 hsn => ?_⟩
  · exact (Nat.Coprime.pow_left 3 (hc 2 Nat.prime_two h2.symm)).dvd_of_dvd_mul_right h8
  · by_cases hsq : s = q
    · subst hsq
      exact hqn (Nat.dvd_of_mul_dvd_mul_right hs.pos hsn)
    · exact h.2 s hs hs2
        ((Nat.Coprime.mul_left (hc s hs hsq) (hc s hs hsq)).dvd_of_dvd_mul_right hsn)

theorem separatedPrimes_of_dvd_twelve {n : ℕ} (hn : n ∣ 12) : SeparatedPrimes n where
  almost := almostSquarefree_of_dvd (k := 3) (by decide) Nat.prime_three.squarefree hn
  lt ℓ m hℓ h5 hd := by
    rcases (Nat.Prime.dvd_mul hℓ).1 (((dvd_mul_right ℓ m).trans hd).trans hn :
      ℓ ∣ 2 ^ 2 * 3) with h | h
    · have := Nat.le_of_dvd two_pos (hℓ.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd three_pos h; omega

/-- A larger prime. -/
theorem SeparatedPrimes.mul_prime {n q : ℕ} (h : SeparatedPrimes n) (hq : q.Prime) (h5 : 5 ≤ q)
    (hnq : n < q) : SeparatedPrimes (n * q) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero h.almost.ne_zero
  have hqn : ¬ q ∣ n := fun hd => (Nat.le_of_dvd hn0 hd).not_gt hnq
  refine ⟨h.almost.mul_prime hq (by omega) hqn, fun ℓ m hℓ hℓ5 hd hm => ?_⟩
  by_cases hℓq : ℓ = q
  · subst hℓq
    rw [mul_comm] at hd
    exact (Nat.le_of_dvd hn0 (Nat.dvd_of_mul_dvd_mul_right hq.pos hd)).trans_lt hnq
  · have h1 : ℓ ∣ n := ((Nat.coprime_primes hℓ hq).2 hℓq).dvd_of_dvd_mul_right
      ((dvd_mul_right ℓ m).trans hd)
    have h2 : ¬ q ∣ m := fun h2 =>
      ((hm q hq h2).trans_le (Nat.le_of_dvd hn0 h1)).not_gt hnq
    exact h.lt ℓ m hℓ hℓ5 (((Nat.coprime_primes hℓ hq).2 hℓq |>.mul_left
      ((Nat.Prime.coprime_iff_not_dvd hq).2 h2).symm).dvd_of_dvd_mul_right hd) hm

/-- The cyclic step for the divisors of 12. -/
theorem cyclicStep_of_dvd_twelve {d : ℕ} (hd : d ∣ 12) : CyclicStep d := by
  have hle := Nat.le_of_dvd (by norm_num) hd
  interval_cases d
  all_goals first
    | exact cyclicStep_twelve
    | exact cyclicStep_mul_of_lt (ℓ := 3) (e := 2) Nat.prime_three (by norm_num)
    | exact cyclicStep_prime_pow Nat.prime_two 0
    | exact cyclicStep_prime_pow Nat.prime_two 1
    | exact cyclicStep_prime_pow Nat.prime_two 2
    | exact cyclicStep_prime_pow Nat.prime_three 1
    | omega

/-- **The cyclic step for separated primes.** -/
theorem SeparatedPrimes.cyclicStep {n d : ℕ} (h : SeparatedPrimes n) (hd : d ∣ n) :
    CyclicStep d := by
  have hdn := h.almost.of_dvd hd
  by_cases h5 : ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ d
  · -- the largest prime of `d` is at least 5
    obtain ⟨ℓ₀, h1, h2, h3⟩ := h5
    have hne : d.primeFactors.Nonempty := ⟨ℓ₀, Nat.mem_primeFactors.2 ⟨h1, h3, hdn.ne_zero⟩⟩
    set ℓ := d.primeFactors.max' hne
    have hmem := d.primeFactors.max'_mem hne
    have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hmem
    have hle : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ ℓ := fun q hq hqd =>
      le_max' _ _ (Nat.mem_primeFactors.2 ⟨hq, hqd, hdn.ne_zero⟩)
    have hℓ5 := h2.trans (hle ℓ₀ h1 h3)
    obtain ⟨m, hm⟩ : ℓ ∣ d := Nat.dvd_of_mem_primeFactors hmem
    rw [hm]
    refine cyclicStep_mul_of_lt hℓ (h.lt ℓ m hℓ hℓ5 (hm ▸ hd) fun q hq hqm => ?_)
    refine lt_of_le_of_ne (hle q hq (hm ▸ hqm.mul_left ℓ)) fun hqℓ => ?_
    exact hdn.2 ℓ hℓ (by omega) (hm ▸ Nat.mul_dvd_mul_left ℓ (hqℓ ▸ hqm))
  · refine cyclicStep_of_dvd_twelve ((Nat.dvd_iff_prime_pow_dvd_dvd 12 d).2 fun q k hq hqk => ?_)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hqd : q ∣ d := (dvd_pow_self q hk.ne').trans hqk
    have hq5 : q < 5 := not_le.1 fun h => h5 ⟨q, hq, h, hqd⟩
    have hq2 := hq.two_le
    interval_cases q
    · have : k < 3 := not_le.1 fun h3 => hdn.1 ((pow_dvd_pow 2 h3).trans hqk)
      exact (pow_dvd_pow 2 (by omega : k ≤ 2)).trans (by norm_num)
    · have : k < 2 := not_le.1 fun h3 => hdn.2 3 hq (by norm_num) ((pow_dvd_pow 3 h3).trans hqk)
      exact (pow_dvd_pow 3 (by omega : k ≤ 1)).trans (by norm_num)
    · exact absurd hq (by norm_num)

/-- **BCI for separated primes.** -/
theorem isBCI_of_separatedPrimes {n : ℕ} [NeZero n] (h : SeparatedPrimes n) : IsBCI n :=
  isBCI_of_cyclicStep h.almost fun _ hd => h.cyclicStep hd

/-! ### `ℓ` blocks of `m` points -/

theorem card_eq_of_webIso {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} {a b : Equiv.Perm (ZMod n)}
    (hab : WebIso (A : Set (ZMod n)) B a b) : #A = #B :=
  (BlockRel.nerveIso (e := a) ⟨fun x => ⟨b x, fun w => hab w x⟩,
    fun y => ⟨b⁻¹ y, fun w => by simpa using hab w (b⁻¹ y)⟩⟩).1

/-- Two chords with isomorphic webs, of at most one note or of all the notes but at most one. -/
theorem affineEquiv_of_trivial {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    {a b : Equiv.Perm (ZMod n)} (hab : WebIso (A : Set (ZMod n)) B a b)
    (h : #A ≤ 1 ∨ n - 1 ≤ #A) : AffineEquiv A B := by
  have hcard := card_eq_of_webIso hab
  rcases h with h | h
  · exact affineEquiv_of_card_le_one hcard h
  · have h1 := (affineEquiv_of_card_le_one (A := Aᶜ) (B := Bᶜ)
      (by rw [card_compl, card_compl, hcard]) (by rw [card_compl, ZMod.card]; omega)).compl
    rwa [compl_compl, compl_compl] at h1

/-- Two difference sets on `n` notes with the same numbers are affine images of each other, or have
at most one note, or at least `n - 1`. -/
def AffineDifferenceSets (n : ℕ) [NeZero n] : Prop :=
  ∀ (A B : Finset (ZMod n)) (k l : ℕ), A.IsDifferenceSet n k l → B.IsDifferenceSet n k l →
    AffineEquiv A B ∨ k ≤ 1 ∨ n - 1 ≤ k

theorem _root_.ZMod.OnlyTrivialDifferenceSets.affine {n : ℕ} [NeZero n]
    (h : OnlyTrivialDifferenceSets n) : AffineDifferenceSets n :=
  fun A _ k l hA _ => .inr (h A k l hA)

/-- The image of a difference set by an isomorphism of webs is one, with the same numbers. -/
theorem isDifferenceSet_of_webIso {n k l : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    {a b : Equiv.Perm (ZMod n)} (hab : WebIso (A : Set (ZMod n)) B a b)
    (hA : A.IsDifferenceSet n k l) : B.IsDifferenceSet n k l := by
  refine ⟨hA.1, (card_eq_of_webIso hab).symm.trans hA.2.1, fun d hd => ?_⟩
  have h := WebIso.diffCount_eq hab (a⁻¹ 0) (a⁻¹ d)
  rw [show a (a⁻¹ d) = d from a.apply_symm_apply d, show a (a⁻¹ 0) = 0 from a.apply_symm_apply 0,
    sub_zero] at h
  exact h.symm.trans (hA.2.2 _ (sub_ne_zero.2 fun h => hd (a⁻¹.injective h)))

/-- **The step for the web of a chord, on `ℓ` blocks of `m` points**, when the only difference sets
on `ℓ m` notes with the same numbers are affine images of each other, or trivial. -/
theorem webStep_of_blockStep {ℓ m : ℕ} [NeZero (ℓ * m)] (hℓ : IsMaxPrime ℓ (ℓ * m))
    (hm : ∀ d, d ∣ m → d ≠ m → d < ℓ) (hm1 : 1 < m) (hℓm : ¬ ℓ ∣ m) (h2 : BlockStep ℓ m)
    (hD : AffineDifferenceSets (ℓ * m)) : WebStep (ℓ * m) := by
  intro A B a b hA hB hab
  by_cases h1 : #A ≤ 1 ∨ ℓ * m - 1 ≤ #A
  · exact .inl (affineEquiv_of_trivial hab h1)
  by_cases hAB : AffineEquiv A B
  · exact .inl hAB
  refine .inr fun K hK hr hc ℓ' hℓ' => ?_
  obtain rfl : ℓ' = ℓ := le_antisymm (hℓ.le _ hℓ'.prime hℓ'.dvd) (hℓ'.le _ hℓ.prime hℓ.dvd)
  rw [Nat.mul_div_cancel_left _ hℓ.prime.pos]
  have hf := isFullCycle_addRight_one (ℓ' * m)
  have hf' : IsFullCycle (ℓ' * m) (a⁻¹ * Equiv.addRight 1 * a) := by simpa using hf.conj_by a⁻¹
  have : MulAction.IsPretransitive K (ZMod (ℓ' * m)) := ⟨fun x y => by
    obtain ⟨k, hk⟩ := hf.trans x y
    exact ⟨⟨_, zpow_mem hr k⟩, hk⟩⟩
  by_cases hP : MulAction.IsPreprimitive K (ZMod (ℓ' * m))
  · have h4 := two_pretransitive_of_isFullCycle hf hr
      (hm1.trans_le (Nat.le_mul_of_pos_left m hℓ.prime.pos))
      (Nat.not_prime_mul hℓ.prime.ne_one hm1.ne')
    obtain ⟨l, hl⟩ := exists_isDifferenceSet hK h4
    rw [ZMod.card] at hl
    exact ((hD A B _ l hl (isDifferenceSet_of_webIso hab hl)).elim hAB h1).elim
  · obtain ⟨E, hE, hE1, hE2⟩ := exists_setoid_of_not_isPreprimitive hP
    exact exists_step_of_blocks hℓ.prime hm hℓm h2 hf hf' hr hc E hE hE1 hE2

/-- **BCI for `ℓ m` notes**, `ℓ ≥ 5` a prime larger than the primes of `m` and than its divisors
other than `m`, `m` with separated primes, given the step on `ℓ` blocks of `m` points and
all difference sets with the same numbers affine images of each other, or trivial. -/
theorem isBCI_of_blockStep {ℓ m : ℕ} [NeZero (ℓ * m)] (hs : SeparatedPrimes m) (hℓ : ℓ.Prime)
    (h5 : 5 ≤ ℓ) (hq : ∀ q ∈ m.primeFactors, q < ℓ) (hm1 : 1 < m)
    (hm : ∀ d, d ∣ m → d ≠ m → d < ℓ)
    (h2 : BlockStep ℓ m) (hD : AffineDifferenceSets (ℓ * m)) : IsBCI (ℓ * m) := by
  have hq' : ∀ q : ℕ, q.Prime → q ∣ m → q < ℓ := fun q h1 h2 =>
    hq q (Nat.mem_primeFactors.2 ⟨h1, h2, by omega⟩)
  have hℓm : ¬ ℓ ∣ m := fun h => lt_irrefl _ (hq' ℓ hℓ h)
  have hmax : IsMaxPrime ℓ (ℓ * m) := ⟨hℓ, dvd_mul_right _ _, fun q h1 h2 =>
    ((Nat.Prime.dvd_mul h1).1 h2).elim (Nat.le_of_dvd hℓ.pos) fun h => (hq' q h1 h).le⟩
  have hstep : ∀ d, d ∣ ℓ * m → d ≠ ℓ * m → CyclicStep d := fun d hd hdn => by
    by_cases hℓd : ℓ ∣ d
    · obtain ⟨e, rfl⟩ := hℓd
      obtain ⟨t, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left hℓ.pos hd
      have ht : 2 ≤ t := (Nat.two_le_iff t).2 ⟨by rintro rfl; simp at hm1, by
        rintro rfl; simp at hdn⟩
      exact cyclicStep_mul_of_lt hℓ (hm e (dvd_mul_right _ _) (by
        have : e ≠ 0 := by rintro rfl; simp at hm1
        nlinarith [Nat.pos_of_ne_zero this]))
    · exact hs.cyclicStep
        (((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓd).symm.dvd_of_dvd_mul_left hd)
  refine isBCI_of_webStep (mul_comm m ℓ ▸ hs.almost.mul_prime hℓ (by omega) hℓm)
    (fun q d hqd hd => hstep d ((dvd_mul_right _ _).trans hd) ?_) fun d _ hd => ?_
  · rintro rfl
    have h1 := Nat.le_of_dvd hmax.pos hd
    have := hqd.prime.two_le
    have := hmax.pos
    nlinarith
  · by_cases hdn : d = ℓ * m
    · subst hdn
      exact webStep_of_blockStep hmax hm hm1 hℓm h2 hD
    · exact (hstep d hd hdn).webStep

/-- **BCI for `ℓ m` notes**, `ℓ < m < 2 ℓ`, `m` not a power of a prime, when two difference
sets with the same numbers are affine images of each other, or trivial. -/
theorem isBCI_of_lt_two_mul {ℓ m : ℕ} [NeZero (ℓ * m)] (hs : SeparatedPrimes m) (hℓ : ℓ.Prime)
    (h5 : 5 ≤ ℓ) (h1 : ℓ < m) (h2 : m < 2 * ℓ) (hm : ¬ IsPrimePow m)
    (hD : AffineDifferenceSets (ℓ * m)) : IsBCI (ℓ * m) := by
  have hd : ∀ d, d ∣ m → d ≠ m → d < ℓ := fun _ => lt_of_dvd_of_lt_two_mul (by omega) h2
  refine isBCI_of_blockStep hs hℓ h5 (fun q hq => ?_) (by omega) hd
    (blockStep_of_lt_two_mul hℓ h1 h2 hm) hD
  obtain ⟨hq, hqm, -⟩ := Nat.mem_primeFactors.1 hq
  exact hd q hqm fun h => hm (h ▸ hq.isPrimePow)

end Squarefree

/-! ### Families -/

theorem separatedPrimes_prime {p : ℕ} (hp : p.Prime) : SeparatedPrimes p := by
  rcases lt_or_ge p 5 with h | h
  · have := hp.two_le
    interval_cases p
    · exact separatedPrimes_of_dvd_twelve (by norm_num)
    · exact separatedPrimes_of_dvd_twelve (by norm_num)
    · exact absurd hp (by norm_num)
  · simpa using (separatedPrimes_of_dvd_twelve (one_dvd _)).mul_prime hp h (by omega)

theorem separatedPrimes_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    SeparatedPrimes (p * q) := by
  rcases lt_or_ge q 5 with h | h
  · have := hp.two_le
    interval_cases q <;> interval_cases p
    · exact separatedPrimes_of_dvd_twelve (by norm_num)
    · exact absurd hq (by norm_num)
    · exact absurd hq (by norm_num)
  · exact (separatedPrimes_prime hp).mul_prime hq h hpq

/-- **A prime number of notes.** -/
theorem isBCI_prime {p : ℕ} [NeZero p] (hp : p.Prime) : IsBCI p :=
  isBCI_of_separatedPrimes (separatedPrimes_prime hp)

/-- **A product of two distinct primes.** -/
theorem isBCI_primeProduct {p q : ℕ} [NeZero (p * q)] (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    IsBCI (p * q) := isBCI_of_separatedPrimes (separatedPrimes_mul hp hq hpq)

/-- **Twice a prime number of notes.** -/
theorem isBCI_twicePrime {p : ℕ} [NeZero (2 * p)] (hp : p.Prime) : IsBCI (2 * p) := by
  rcases hp.two_le.eq_or_lt with rfl | h
  · exact isBCI_of_separatedPrimes (separatedPrimes_of_dvd_twelve (by norm_num))
  · exact isBCI_primeProduct Nat.prime_two hp h

/-- **Four times an odd prime number of notes.** -/
theorem isBCI_fourP {p : ℕ} [NeZero (4 * p)] (hp : p.Prime) (h2 : p ≠ 2) : IsBCI (4 * p) := by
  refine isBCI_of_separatedPrimes ?_
  rcases lt_or_ge p 5 with h | h
  · have := hp.two_le
    interval_cases p
    · exact absurd rfl h2
    · exact separatedPrimes_of_dvd_twelve (by norm_num)
    · exact absurd hp (by norm_num)
  · exact (separatedPrimes_of_dvd_twelve (by norm_num)).mul_prime hp h (by omega)

/-- **`p q r` notes**, for primes `p < q` and `r > p q`: 42, 66, 78, … notes. -/
theorem isBCI_mul_mul {p q r : ℕ} [NeZero (p * q * r)] (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : p * q < r) : IsBCI (p * q * r) :=
  isBCI_of_separatedPrimes ((separatedPrimes_mul hp hq hpq).mul_prime hr
    (by nlinarith [hp.two_le]) hqr)

/-- **`4 p q` notes**, for primes `p ≥ 5` and `q > 4 p`: 460 notes and more. -/
theorem isBCI_four_mul_mul {p q : ℕ} [NeZero (4 * p * q)] (hp : p.Prime) (hq : q.Prime)
    (h5 : 5 ≤ p) (hpq : 4 * p < q) : IsBCI (4 * p * q) :=
  isBCI_of_separatedPrimes (((separatedPrimes_of_dvd_twelve (by norm_num)).mul_prime hp h5
    (by omega)).mul_prime hq (by omega) hpq)

/-- **`12 p` notes**, for primes `p ≥ 13`: 156, 204, 228, … notes. -/
theorem isBCI_twelve_mul {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (h : 12 < p) : IsBCI (12 * p) :=
  isBCI_of_separatedPrimes ((separatedPrimes_of_dvd_twelve dvd_rfl).mul_prime hp (by omega) h)

/-! ### Numbers -/

theorem isBCI_twelve : IsBCI 12 := isBCI_of_separatedPrimes (separatedPrimes_of_dvd_twelve dvd_rfl)

theorem isBCI_30 : IsBCI 30 :=
  isBCI_of_lt_two_mul (ℓ := 5) (m := 6) (separatedPrimes_of_dvd_twelve (by norm_num)) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by decide +kernel)
    (onlyTrivialDifferenceSets_of_prime (by norm_num)).affine

theorem isBCI_42 : IsBCI 42 := isBCI_mul_mul (p := 2) (q := 3) (r := 7) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)

theorem isBCI_66 : IsBCI 66 := isBCI_mul_mul (p := 2) (q := 3) (r := 11) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)

theorem isBCI_70 : IsBCI 70 :=
  isBCI_of_lt_two_mul (ℓ := 7) (m := 10)
    (separatedPrimes_mul (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    onlyTrivialDifferenceSets_70.affine

theorem isBCI_78 : IsBCI 78 := isBCI_mul_mul (p := 2) (q := 3) (r := 13) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num)

theorem isBCI_84 : IsBCI 84 :=
  isBCI_of_lt_two_mul (ℓ := 7) (m := 12) (separatedPrimes_of_dvd_twelve dvd_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (onlyTrivialDifferenceSets_of_prime (by norm_num)).affine

/-- **105 notes**: 7 blocks of 15 points (`BCIBlockStepFifteen.lean`). -/
theorem isBCI_105 : IsBCI 105 :=
  isBCI_of_blockStep (ℓ := 7) (m := 15)
    (separatedPrimes_mul (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    lt_seven_of_dvd_fifteen blockStep_seven_fifteen onlyTrivialDifferenceSets_105.affine

theorem isBCI_132 : IsBCI 132 :=
  isBCI_of_lt_two_mul (ℓ := 11) (m := 12) (separatedPrimes_of_dvd_twelve dvd_rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (onlyTrivialDifferenceSets_of_prime (by norm_num)).affine

theorem isBCI_154 : IsBCI 154 :=
  isBCI_of_lt_two_mul (ℓ := 11) (m := 14)
    (separatedPrimes_mul (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    onlyTrivialDifferenceSets_154.affine

theorem isBCI_156 : IsBCI 156 := isBCI_twelve_mul (p := 13) (by norm_num) (by norm_num)

theorem isBCI_165 : IsBCI 165 :=
  isBCI_of_lt_two_mul (ℓ := 11) (m := 15)
    (separatedPrimes_mul (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    onlyTrivialDifferenceSets_165.affine

theorem isBCI_182 : IsBCI 182 :=
  isBCI_of_lt_two_mul (ℓ := 13) (m := 14)
    (separatedPrimes_mul (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (onlyTrivialDifferenceSets_of_prime (by norm_num)).affine

theorem isBCI_195 : IsBCI 195 :=
  isBCI_of_lt_two_mul (ℓ := 13) (m := 15)
    (separatedPrimes_mul (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    onlyTrivialDifferenceSets_195.affine

theorem isBCI_220 : IsBCI 220 :=
  isBCI_of_lt_two_mul (ℓ := 11) (m := 20)
    ((separatedPrimes_of_dvd_twelve (n := 4) (by norm_num)).mul_prime
    Nat.prime_five le_rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    onlyTrivialDifferenceSets_220.affine

theorem isBCI_231 : IsBCI 231 :=
  isBCI_of_lt_two_mul (ℓ := 11) (m := 21)
    (separatedPrimes_mul (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    onlyTrivialDifferenceSets_231.affine

theorem isBCI_260 : IsBCI 260 :=
  isBCI_of_lt_two_mul (ℓ := 13) (m := 20)
    ((separatedPrimes_of_dvd_twelve (n := 4) (by norm_num)).mul_prime
    Nat.prime_five le_rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    onlyTrivialDifferenceSets_260.affine

/-- An affine image, from the two descriptions of the notes by one chord `S`. -/
theorem affineEquiv_of_mem_iff {n : ℕ} [NeZero n] {A S : Finset (ZMod n)} {t h : ZMod n}
    (ht : IsUnit t) (hA : ∀ x, x ∈ A ↔ t * x + h ∈ S) : AffineEquiv A S := by
  obtain ⟨v, hv⟩ := ht.exists_right_inv
  refine ⟨t, v, h, hv, ?_⟩
  ext y
  simp only [mem_image, hA]
  refine ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨v * (y - h), ?_, ?_⟩⟩
  · rwa [show t * (v * (y - h)) + h = y by linear_combination (y - h) * hv]
  · linear_combination (y - h) * hv

/-- **On 273 notes the difference sets with the same numbers are affine images of each other**, or
trivial. -/
theorem affineDifferenceSets_273 : AffineDifferenceSets 273 := by
  -- at most half of the notes
  have half : ∀ (A B : Finset (ZMod 273)) (k l : ℕ), A.IsDifferenceSet 273 k l →
      B.IsDifferenceSet 273 k l → 2 * k ≤ 273 → AffineEquiv A B ∨ k ≤ 1 := by
    intro A B k l hA hB hk2
    have h1 := hA.mul_sub_one_eq
    have h2 : k ≤ 1 ∨ k = 17 ∧ l = 1 := by
      have : k ≤ 136 := by omega
      interval_cases k <;> omega
    refine h2.symm.imp_left ?_
    rintro ⟨rfl, rfl⟩
    obtain ⟨t, h, ht, hA'⟩ := exists_affine_singer273 hA
    obtain ⟨t', h', ht', hB'⟩ := exists_affine_singer273 hB
    exact (affineEquiv_of_mem_iff ht hA').trans (affineEquiv_of_mem_iff ht' hB').symm
  intro A B k l hA hB
  rcases le_or_gt (2 * k) 273 with h | h
  · exact (half A B k l hA hB h).imp_right .inl
  · have := half Aᶜ Bᶜ _ _ (isDifferenceSet_compl hA) (isDifferenceSet_compl hB) (by omega)
    refine this.imp (fun h => ?_) fun h => .inr (by omega)
    simpa using h.compl

theorem isBCI_273 : IsBCI 273 :=
  isBCI_of_lt_two_mul (ℓ := 13) (m := 21)
    (separatedPrimes_mul (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    affineDifferenceSets_273

theorem isBCI_286 : IsBCI 286 :=
  isBCI_of_lt_two_mul (ℓ := 13) (m := 22)
    (separatedPrimes_mul (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    onlyTrivialDifferenceSets_286.affine

theorem isBCI_380 : IsBCI 380 :=
  isBCI_of_lt_two_mul (ℓ := 19) (m := 20)
    ((separatedPrimes_of_dvd_twelve (n := 4) (by norm_num)).mul_prime
    Nat.prime_five le_rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (onlyTrivialDifferenceSets_of_prime (by norm_num)).affine

theorem isBCI_460 : IsBCI 460 :=
  isBCI_four_mul_mul (p := 5) (q := 23) (by norm_num) (by norm_num) le_rfl (by norm_num)

end OrbitCover
