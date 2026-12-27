module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralCofactorClasses
public import KnownResultsPaperLib.Combinatorics.Additive.SpectralReduction
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Fuglede's conjecture on a pulse cycle of `p ^ k * q` pulses

For two different primes `p` and `q`, a nonempty rhythm of a cycle of `p ^ k * q` pulses tiles it
if and only if it is spectral (`TilingCanons.fugledeOnClock_prime_pow_mul_prime`). The cycles of
12, 24, 48 and 96 pulses are cases with `p = 2` and `q = 3`.

**Source of the statement.** R. D. Malikiosis, M. N. Kolountzakis, *Fuglede's conjecture on cyclic
groups of order p^n q*, Discrete Analysis 2017:12, Theorem 1.2 p. 2 (arXiv:1612.01328v2; their
proof is section 5, pp. 9-14).

**The proof** puts together steps of a later article, there for `p ^ n * q ^ 2`:
G. Kiss, R. D. Malikiosis, G. Somlai, M. Vizer, *On the discrete Fuglede and Pompeiu
problems*, Analysis & PDE 13 (2020), arXiv:1807.02844v3,
Lemma 4.4 p. 12, Propositions 4.6 and 4.8 p. 13, and Lemma 6.1 pp. 17-18.
Tiling gives spectral by Coven-Meyerowitz and Łaba, as for every cycle whose length has at most
two prime factors (`SpectralCanons.lean`). For the converse, by induction on `k`, let `B` be a
spectrum of `A`.

1. If `B` lies in one class modulo `p` or modulo `q`, the question reduces to a shorter cycle
   (`SpectralReduction.lean`). Otherwise two frequencies differ by a unit, so `Φ_n` divides the mask
   of `A`, for `n` the number of pulses (`cyclotomic_dvd_of_not_class`).
2. Then the counts of `A` satisfy a *four-term relation* (`classCount_four_terms`), so either `A` is
   a union of classes modulo `n / p`, and the question again reduces to a shorter cycle, or two
   points of `A` are `n / q` apart, and `Φ_q` divides the mask of `B`
   (`periodic_or_cyclotomic_dvd`).
3. In the last case `q` divides the size of `A`, and `A` tiles by `SpectralCofactorClasses.lean`.

The four-term relation comes from PaperLib's cuboid criterion for a cyclotomic divisor
(AI-written, agent-reviewed).-/

@[expose] public section

namespace TilingCanons

open ZMod Polynomial

section Count

variable {n : ℕ} [NeZero n]

/-- The points of `A` in a class modulo `c`, counted. -/
def classCount (A : Finset (ZMod n)) (c : ℕ) (x : ZMod c) : ℕ :=
  (A.filter fun a => (a.val : ZMod c) = x).card

theorem inducedWeight_setWeight (A : Finset (ZMod n)) (c : ℕ) (x : ZMod c) :
    inducedWeight c (setWeight A) x = classCount A c x := by
  classical
  simp only [classCount, inducedWeight_apply, setWeight_apply, Finset.sum_ite_mem,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  congr 1
  ext a
  simp [and_comm]

theorem card_inter_grid (A : Finset (ZMod n)) {c : ℕ} (hc : c ∣ n) (x : ZMod n) :
    (A ∩ grid x c).card = classCount A c (x.val : ZMod c) := by
  classical
  unfold classCount
  congr 1
  ext a
  rw [Finset.mem_inter, Finset.mem_filter, mem_grid_iff_mod_eq hc, ZMod.natCast_eq_natCast_iff']

omit [NeZero n] in
/-- Counting by classes modulo a multiple. -/
theorem classCount_eq_sum (A : Finset (ZMod n)) {c d : ℕ} [NeZero d] (h : c ∣ d) (x : ZMod c) :
    classCount A c x = ∑ z ∈ Finset.univ.filter (fun z : ZMod d => ZMod.castHom h (ZMod c) z = x),
      classCount A d z := by
  classical
  unfold classCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : ZMod n => (a.val : ZMod d))
    (t := Finset.univ.filter (fun z : ZMod d => ZMod.castHom h (ZMod c) z = x))]
  · refine Finset.sum_congr rfl fun z hz => ?_
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine ⟨fun ha => ⟨ha.1.1, ha.2⟩, fun ha => ⟨⟨ha.1, ?_⟩, ha.2⟩⟩
    rw [← hz, ← ha.2, map_natCast]
  · intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha ⊢
    rw [map_natCast, ha.2]

/-- `d` divides `x.val` when `x` is zero modulo `d`, for `d ∣ n`. -/
theorem dvd_val_iff {d : ℕ} (hd : d ∣ n) (x : ZMod n) :
    d ∣ x.val ↔ ZMod.castHom hd (ZMod d) x = 0 := by
  rw [← natCast_val_eq_castHom hd, ZMod.natCast_eq_zero_iff]

theorem classCount_pos_iff {A : Finset (ZMod n)} {d : ℕ} (hd : d ∣ n) (x : ZMod d) :
    0 < classCount A d x ↔ ∃ a ∈ A, ZMod.castHom hd (ZMod d) a = x := by
  rw [classCount, Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    exact ⟨a, h1, by rw [← natCast_val_eq_castHom hd]; exact h2⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_filter.2 ⟨ha, natCast_val_eq_castHom hd a⟩⟩

theorem classCount_self (A : Finset (ZMod n)) (x : ZMod n) :
    classCount A n x = if x ∈ A then 1 else 0 := by
  classical
  simp only [classCount, ZMod.natCast_zmod_val, Finset.filter_eq']
  split_ifs <;> simp

end Count

section FourTerms

variable {n : ℕ} [NeZero n] {p q D : ℕ} [NeZero D] {A : Finset (ZMod n)}

/-- **The four-term relation.** If the primes of `D` are `p` and `q` and `Φ_D` divides the mask of
`A`, the counts of `A` in the classes modulo `D` satisfy `c(z) + c(z + u + v) = c(z + u) + c(z + v)`
for `u` a multiple of `D / p` and `v` a multiple of `D / q`. -/
theorem classCount_four_terms (hpq : p ≠ q) (hfac : D.primeFactors = {p, q}) (hn : D ∣ n)
    (h : cyclotomic D ℤ ∣ setMaskPoly A) (s t : ℕ) (z : ZMod D) :
    (classCount A D z : ℤ) - classCount A D (z + s * ((D / p : ℕ) : ZMod D)) =
      classCount A D (z + t * ((D / q : ℕ) : ZMod D)) -
        classCount A D (z + t * ((D / q : ℕ) : ZMod D) + s * ((D / p : ℕ) : ZMod D)) := by
  classical
  -- one step in each direction
  have h1 : ∀ z : ZMod D, (classCount A D z : ℤ) - classCount A D (z + ((D / p : ℕ) : ZMod D)) =
      classCount A D (z + ((D / q : ℕ) : ZMod D)) -
        classCount A D (z + ((D / q : ℕ) : ZMod D) + ((D / p : ℕ) : ZMod D)) := by
    intro z
    have h1 := (isCuboidNull_iff_forall_canonicalStep _).1
      ((cyclotomic_dvd_setMaskPoly_iff_isCuboidNull hn A).1 h) z
    rw [cuboidEval_singleton_zero_cuboidWeight, hfac,
      Finset.sum_powerset_insert (by simp [hpq]),
      show ({q} : Finset ℕ).powerset = {∅, {q}} from rfl, Finset.sum_pair (by simp),
      Finset.sum_pair (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.sum_insert (by simp)] at h1
    simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
      inducedWeight_setWeight, add_zero, Finset.card_pair hpq, Finset.sum_pair hpq] at h1
    have e : z + ((D / q : ℕ) : ZMod D) + ((D / p : ℕ) : ZMod D) =
      z + (((D / p : ℕ) : ZMod D) + ((D / q : ℕ) : ZMod D)) := by ring
    rw [e]
    linear_combination h1
  -- many steps in the direction of `q`
  have h2 : ∀ (t : ℕ) (z : ZMod D),
      (classCount A D z : ℤ) - classCount A D (z + ((D / p : ℕ) : ZMod D)) =
      classCount A D (z + t * ((D / q : ℕ) : ZMod D)) -
        classCount A D (z + t * ((D / q : ℕ) : ZMod D) + ((D / p : ℕ) : ZMod D)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro z
      rw [ih z, h1, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
  -- many steps in the direction of `p`
  induction s with
  | zero => simp
  | succ s ih =>
    have h3 := h2 t (z + s * ((D / p : ℕ) : ZMod D))
    have e1 : z + ((s + 1 : ℕ) : ZMod D) * ((D / p : ℕ) : ZMod D) =
        z + s * ((D / p : ℕ) : ZMod D) + ((D / p : ℕ) : ZMod D) := by push_cast; ring
    have e2 : z + t * ((D / q : ℕ) : ZMod D) + ((s + 1 : ℕ) : ZMod D) * ((D / p : ℕ) : ZMod D) =
        z + s * ((D / p : ℕ) : ZMod D) + t * ((D / q : ℕ) : ZMod D) + ((D / p : ℕ) : ZMod D) := by
      push_cast; ring
    have e3 : z + s * ((D / p : ℕ) : ZMod D) + t * ((D / q : ℕ) : ZMod D) =
        z + t * ((D / q : ℕ) : ZMod D) + s * ((D / p : ℕ) : ZMod D) := by ring
    rw [e1, e2]
    rw [e3] at h3 ⊢
    linear_combination ih + h3

end FourTerms

section TwoPrimes

variable {n : ℕ} [NeZero n] {p q : ℕ} {A B : Finset (ZMod n)}

/-- If the primes of `n` are `p` and `q` and `Φ_n` divides the mask of `A`, then `A` is a union of
classes modulo `n / p`, or it holds two points at distance `n / q` and `Φ_q` divides the mask of
its spectrum `B`. -/
theorem periodic_or_cyclotomic_dvd (hq : q.Prime) (hpq : p ≠ q)
    (hfac : n.primeFactors = {p, q}) (hAB : ZMod.IsSpectralPair A B)
    (h : cyclotomic n ℤ ∣ setMaskPoly A) :
    (∀ a ∈ A, ∀ x : ZMod n, x.val % (n / p) = a.val % (n / p) → x ∈ A) ∨
      cyclotomic q ℤ ∣ setMaskPoly B := by
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hfac]; simp)
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hfac]; simp)
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha, x, hx, hxA⟩, hB⟩ := hcon
  obtain ⟨s, hs⟩ := (dvd_val_sub_iff (Nat.div_dvd_of_dvd hpn) x a).2 hx
  have hxa : x = a + s * ((n / p : ℕ) : ZMod n) := by
    rw [← Nat.cast_mul, mul_comm s, ← hs, ZMod.natCast_zmod_val]; ring
  have h4 := classCount_four_terms hpq hfac dvd_rfl h s 1 a
  rw [← hxa, classCount_self, classCount_self, classCount_self, classCount_self, ite_eq_left ha,
    ite_eq_right hxA, Nat.cast_one (R := ZMod n), one_mul] at h4
  have h5 : a + ((n / q : ℕ) : ZMod n) ∈ A := by
    by_contra h0
    rw [ite_eq_right h0] at h4
    split_ifs at h4 <;> simp at h4
  refine hB ?_
  have hqpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hqn) hq.pos
  have hval : ((n / q : ℕ) : ZMod n).val = n / q :=
    ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos n) hq.one_lt)
  have h6 := cyclotomic_dvd_of_isSpectralPair hAB.symm h5 ha (by
    rw [Ne, add_eq_left, ← ZMod.val_eq_zero, hval]
    exact hqpos.ne')
  rwa [add_sub_cancel_left, hval, Nat.gcd_eq_left (Nat.div_dvd_of_dvd hqn),
    Nat.div_div_self hqn (NeZero.ne n)] at h6

/-- If the primes of `n` are `p` and `q` and the spectrum `B` lies in no single class modulo `p` or
modulo `q`, then `Φ_n` divides the mask of `A`. -/
theorem cyclotomic_dvd_of_not_class (hp : p.Prime) (hq : q.Prime)
    (hfac : n.primeFactors = {p, q}) (hAB : ZMod.IsSpectralPair A B)
    (h1 : ¬ ∀ b ∈ B, ∀ b' ∈ B, p ∣ (b - b').val) (h2 : ¬ ∀ b ∈ B, ∀ b' ∈ B, q ∣ (b - b').val) :
    cyclotomic n ℤ ∣ setMaskPoly A := by
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hfac]; simp)
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hfac]; simp)
  obtain ⟨b, hb, b', hb', hnp, hnq⟩ : ∃ b ∈ B, ∃ b' ∈ B, ¬ p ∣ (b - b').val ∧
      ¬ q ∣ (b - b').val := by
    simp only [dvd_val_sub_iff hpn, dvd_val_sub_iff hqn, not_forall] at h1 h2 ⊢
    obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := h1
    obtain ⟨c₁, hc₁, c₂, hc₂, hc⟩ := h2
    by_cases hy : b₁.val % q = b₂.val % q
    · obtain ⟨c, hcB, hcy⟩ : ∃ c ∈ B, ¬ c.val % q = b₁.val % q := by
        by_cases h0 : c₁.val % q = b₁.val % q
        · exact ⟨c₂, hc₂, fun h3 => hc (h0.trans h3.symm)⟩
        · exact ⟨c₁, hc₁, h0⟩
      by_cases hx : c.val % p = b₁.val % p
      · exact ⟨c, hcB, b₂, hb₂, fun h3 => hb (hx.symm.trans h3), fun h3 => hcy (h3.trans hy.symm)⟩
      · exact ⟨c, hcB, b₁, hb₁, hx, hcy⟩
    · exact ⟨b₁, hb₁, b₂, hb₂, hb, hy⟩
  have hne : b ≠ b' := by
    rintro rfl
    exact hnp (by simp)
  have hg : Nat.gcd (b - b').val n = 1 := by
    by_contra hg
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hg
    have hrn : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hr, hrg.trans (Nat.gcd_dvd_right _ _), NeZero.ne n⟩
    rw [hfac, Finset.mem_insert, Finset.mem_singleton] at hrn
    rcases hrn with rfl | rfl
    · exact hnp (hrg.trans (Nat.gcd_dvd_left _ _))
    · exact hnq (hrg.trans (Nat.gcd_dvd_left _ _))
  have := cyclotomic_dvd_of_isSpectralPair hAB hb hb' hne
  rwa [hg, Nat.div_one] at this

/-- Fuglede's conjecture does not depend on how the number of pulses is written. -/
theorem FugledeOnClock.of_eq {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (hF : FugledeOnClock n) :
    FugledeOnClock m := by
  subst h
  exact hF

/-- When at most two primes are repeated in the length, only one direction of Fuglede's conjecture
is left to prove. -/
theorem fugledeOnClock_of_spectral_of_sq {n : ℕ} [NeZero n]
    (hn : (n.primeFactors.filter fun t => t ^ 2 ∣ n).card ≤ 2)
    (h : ∀ A B : Finset (ZMod n), A.Nonempty → ZMod.IsSpectralPair A B → ∃ C, IsTiling A C) :
    FugledeOnClock n := by
  refine fun A hA => ⟨fun ⟨B, hB⟩ =>
    (isSpectral_of_isTiling_of_card_sq_primeFactors_le_two hn hB).1, fun hs => ?_⟩
  obtain ⟨B, hAB⟩ := ZMod.isSpectral_iff.1 ((isSpectral_iff_zmod_isSpectral A).1 hs)
  exact h A B hA hAB

/-- The same with at most two primes. -/
theorem fugledeOnClock_of_spectral {n : ℕ} [NeZero n] (hn : n.primeFactors.card ≤ 2)
    (h : ∀ A B : Finset (ZMod n), A.Nonempty → ZMod.IsSpectralPair A B → ∃ C, IsTiling A C) :
    FugledeOnClock n :=
  fugledeOnClock_of_spectral_of_sq ((Finset.card_filter_le _ _).trans hn) h

theorem primeFactors_pow_mul_pow (hp : p.Prime) (hq : q.Prime) {k e : ℕ} (hk : k ≠ 0)
    (he : e ≠ 0) : (p ^ k * q ^ e).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_prime_pow hk hp, Nat.primeFactors_prime_pow he hq]
  rfl

end TwoPrimes

/-- `p ^ a * s ^ b` has at most two prime factors. -/
theorem card_primeFactors_pow_mul_pow_le {p s : ℕ} (hp : p.Prime) (hs : s.Prime) (a b : ℕ) :
    (p ^ a * s ^ b).primeFactors.card ≤ 2 := by
  refine (Finset.card_le_card fun t ht => ?_).trans (Finset.card_le_two (a := p) (b := s))
  rw [Finset.mem_insert, Finset.mem_singleton]
  have htp := Nat.prime_of_mem_primeFactors ht
  rcases htp.dvd_mul.1 (Nat.dvd_of_mem_primeFactors ht) with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq htp hp).1 (htp.dvd_of_dvd_pow h1))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq htp hs).1 (htp.dvd_of_dvd_pow h1))

/-- **Fuglede's conjecture on a pulse cycle of `p ^ k * q` pulses**, `p ≠ q` primes: a nonempty
rhythm tiles the cycle if and only if it is spectral. -/
theorem fugledeOnClock_prime_pow_mul_prime {p q k : ℕ} [NeZero (p ^ k * q)] (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) : FugledeOnClock (p ^ k * q) := by
  have hN0 : ∀ k e, NeZero (p ^ k * q ^ e) := fun k e =>
    ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have hpk0 : ∀ k, NeZero (p ^ k) := fun k => ⟨pow_ne_zero _ hp.ne_zero⟩
  have hqe0 : ∀ e, NeZero (q ^ e) := fun e => ⟨pow_ne_zero _ hq.ne_zero⟩
  suffices H : ∀ k, FugledeOnClock (p ^ k * q ^ 1) from (H k).of_eq (by rw [pow_one])
  intro k
  induction k with
  | zero => exact (fugledeOnClock_prime_pow (p := q) (k := 1) hq).of_eq (by simp)
  | succ k ih =>
    have hfac := primeFactors_pow_mul_pow hp hq (Nat.succ_ne_zero k) one_ne_zero
    refine fugledeOnClock_of_spectral (hfac ▸ Finset.card_le_two) fun A B hA hAB => ?_
    have hNp : p ^ (k + 1) * q ^ 1 = p * (p ^ k * q ^ 1) := by ring
    by_cases h1 : ∀ b ∈ B, ∀ b' ∈ B, p ∣ (b - b').val
    · exact exists_isTiling_of_spectrum_class hNp ih hA hAB h1
    by_cases h2 : ∀ b ∈ B, ∀ b' ∈ B, q ∣ (b - b').val
    · exact exists_isTiling_of_spectrum_class (M := p ^ (k + 1)) (by ring)
        (fugledeOnClock_prime_pow hp) hA hAB h2
    rcases periodic_or_cyclotomic_dvd hq hpq hfac hAB
      (cyclotomic_dvd_of_not_class hp hq hfac hAB h1 h2) with h3 | h3
    · refine exists_isTiling_of_periodic hNp ih hA hAB ?_
      have hdiv : p ^ (k + 1) * q ^ 1 / p = p ^ k * q ^ 1 := by
        rw [hNp, Nat.mul_div_cancel_left _ hp.pos]
      rwa [hdiv] at h3
    · refine exists_isTiling_of_pow_dvd_card hp hq hpq hA hAB ?_
      have : Fact q.Prime := ⟨hq⟩
      have h4 := map_dvd (evalRingHom 1) h3
      rw [coe_evalRingHom, eval_one_setMaskPoly, eval_one_cyclotomic_prime,
        Int.natCast_dvd_natCast, ← hAB.card_eq] at h4
      exact (pow_one q).dvd.trans h4

/-- The 12-pulse cycle. -/
theorem fugledeOnClock_twelve : FugledeOnClock 12 :=
  haveI : NeZero (2 ^ 2 * 3) := ⟨by norm_num⟩
  fugledeOnClock_prime_pow_mul_prime (p := 2) (q := 3) (k := 2) Nat.prime_two Nat.prime_three
    (by norm_num)

/-- The 24-pulse cycle. -/
theorem fugledeOnClock_twentyfour : FugledeOnClock 24 :=
  haveI : NeZero (2 ^ 3 * 3) := ⟨by norm_num⟩
  fugledeOnClock_prime_pow_mul_prime (p := 2) (q := 3) (k := 3) Nat.prime_two Nat.prime_three
    (by norm_num)

/-- The 48-pulse cycle. -/
theorem fugledeOnClock_fortyeight : FugledeOnClock 48 :=
  haveI : NeZero (2 ^ 4 * 3) := ⟨by norm_num⟩
  fugledeOnClock_prime_pow_mul_prime (p := 2) (q := 3) (k := 4) Nat.prime_two Nat.prime_three
    (by norm_num)

/-- The 96-pulse cycle. -/
theorem fugledeOnClock_ninetysix : FugledeOnClock 96 :=
  haveI : NeZero (2 ^ 5 * 3) := ⟨by norm_num⟩
  fugledeOnClock_prime_pow_mul_prime (p := 2) (q := 3) (k := 5) Nat.prime_two Nat.prime_three
    (by norm_num)

end TilingCanons
