module

public import KnownResultsPaperLib.Combinatorics.Additive.GoodClocks

/-!
# A voice with a prime-power number of onsets: on `p^a q^b` pulses, a canon repeats

A. D. Sands, *On the factorisation of finite abelian groups*, Acta Math. Acad. Sci. Hungar. 8
(1957) 65–86, doi:10.1007/BF02025232, Thm 2 p. 69: if a finite cyclic group is a direct sum
`A ⊕ B` and `A` has a prime-power number of elements, `A` or `B` is periodic. Here it is proved
for pulse cycles whose length has at most two prime factors, `N = p^a q^b`
(`isPeriodic_or_of_card_dvd_prime_pow`): a rhythm with `p^μ` onsets that tiles such a cycle, or
its pattern of entries, repeats after fewer pulses than the cycle. It is the step that
`GoodClocks.lean` proves for `N = p^k q` (there `b = 1`), and the case Sands uses to reduce his
Thm 3 (`p² q²`, `GoodClocksSquares.lean`) to factors of `p q` onsets each.

In music: on 36 or 72 pulses (`2² 3²`, `2³ 3²`), a rhythm of 2, 4 or 8 onsets, or of 3 or 9,
never makes a Vuza canon. The Vuza canons on 72 pulses have voices of 6 and 12 onsets.

## How the proof goes

Write `F ⊕ E = ℤ/N`, `|F|` dividing `p^a`, and `Φ_d ∣ F` for "the cyclotomic polynomial `Φ_d`
divides the mask polynomial of `F`". A set repeats after `N/p` pulses when `Φ_{p^a q^j}` divides
its mask for every `j ≤ b` (Amiot's Thm 3.28, `vadd_eq_self_of_cyclotomic_top`), and after `N/q`
when every `Φ_{p^i q^b}` does.

1. If `Φ_{p^a} ∤ F`: dilate `F` by `q^b` (Tijdeman's theorem; `q^b` is prime to `|F|`). The mask
   of `q^b F` is `F(X^{q^b})` modulo `X^N − 1`, and `Φ_{p^a q^j}` divides `F(X^{q^b})` only if
   `Φ_{p^a}` divides `F`. So every `Φ_{p^a q^j}` divides `E`, which repeats after `N/p`.
2. If `Φ_{p^a q^j} ∣ F` for every `j ≤ b`: `F` repeats after `N/p`.
3. Otherwise `Φ_{p^a} ∣ F` and `Φ_{p^a q^j} ∤ F` for some `1 ≤ j ≤ b`; then `E` repeats after
   `N/q` (`keyStatementTwoPrimes`, by induction on `a + b`). Translate so that `0 ∈ F ∩ E` and
   use Sands' theorem for two primes (one voice lies in `pℤ` or `qℤ`):
   - `F ⊆ pℤ`: the contraction of `F` to `ℤ/(N/p)` meets the same hypotheses (with `a − 1`)
     against every slice of `E`, so every slice repeats after `N/(pq)`, and `E` after `N/q`;
   - `F ⊆ qℤ`: the same with `b − 1` (here `j ≥ 2`, since `Φ_{p^a q} ∣ F` follows from
     `Φ_{p^a} ∣ F` when `F ⊆ qℤ`);
   - `E ⊆ pℤ`: if `a = 1` the slices of `F` are single pulses and the contraction of `E` is the
     whole cycle; if `a ≥ 2`, some slice `F_ν` has `Φ_{p^(a-1) q^j} ∤ F_ν` and every slice has
     `Φ_{p^(a-1)} ∣ F_ν` (multisection), so the contraction of `E` repeats by induction;
   - `E ⊆ qℤ` cannot happen: `q` would divide `|F|`.

This is the proof of `GoodClocks.lean` with the second exponent let free; Sands' own proof of
Thm 2 (pp. 69–73) runs over any number of primes and is not followed here.

Built on, from PaperLib (AI-written, agent-reviewed only): Sands' theorem for two primes
`ZMod.sands_subgroup_of_two_primes` (`Tijdeman.lean`; A. D. Sands, Proc. Edinburgh Math. Soc. 22
(1979) 17–21, Thm 4 p. 20; Coven–Meyerowitz, J. Algebra 212 (1999), Lemma 2.4 p. 6), the
subgroup reduction `ZMod.IsTiling.cosetSlice_of_subset_grid` and Tijdeman's dilation
`ZMod.IsTiling.dilateSetNat_left` (`SubgroupReduction.lean`; Coven–Meyerowitz, Lemmas 2.2 and 2.5
pp. 6–7), and the cyclotomic scaling lemmas there; from this repository, the lifting lemmas of
`GoodClocks.lean` and Amiot's Thm 3.28 (E. Amiot, *Music Through Fourier Space*, Springer 2016,
Thm 3.28 p. 67) through `vadd_eq_self_of_forall_cyclotomic_dvd`.

Ours: the statements, the proof and its Lean. The theorem (for every finite cyclic group) is
Sands'.
-/

@[expose] public section

open scoped Pointwise
open Polynomial

namespace TilingCanons

open ZMod

variable {M p q : ℕ}

/-! ### Cyclotomic factors under `X ↦ X^{q^i}` -/

/-- `Φ_{q^i s}` divides `F(X^{q^i})` exactly when `Φ_s` divides `F` (`q` prime, `s ≥ 1`). -/
theorem cyclotomic_pow_mul_dvd_comp_X_pow_pow_iff (hq : q.Prime) {s : ℕ} (hs : 1 ≤ s) (i : ℕ)
    (F : ℤ[X]) : cyclotomic (q ^ i * s) ℤ ∣ F.comp (X ^ q ^ i) ↔ cyclotomic s ℤ ∣ F := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : F.comp (X ^ q ^ (i + 1)) = (F.comp (X ^ q ^ i)).comp (X ^ q) := by
      rw [comp_assoc, X_pow_comp, ← pow_mul, ← pow_succ']
    rw [e, show q ^ (i + 1) * s = q * (q ^ i * s) by ring,
      cyclotomic_mul_dvd_comp_X_pow_iff hq (Nat.one_le_iff_ne_zero.mpr
        (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (by omega))), ih]

/-- For `q ∤ s`, `Φ_s` divides `F(X^{q^i})` exactly when it divides `F`. -/
theorem cyclotomic_dvd_comp_X_pow_pow_iff_of_not_dvd (hq : q.Prime) {s : ℕ} (hs : ¬ q ∣ s)
    (i : ℕ) (F : ℤ[X]) : cyclotomic s ℤ ∣ F.comp (X ^ q ^ i) ↔ cyclotomic s ℤ ∣ F := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : F.comp (X ^ q ^ (i + 1)) = (F.comp (X ^ q ^ i)).comp (X ^ q) := by
      rw [comp_assoc, X_pow_comp, ← pow_mul, ← pow_succ']
    rw [e, cyclotomic_dvd_comp_X_pow_iff_of_not_dvd hq hs, ih]

/-- For `j ≤ i` and `q ∤ s`: `Φ_{s q^j}` divides `F(X^{q^i})` exactly when `Φ_s` divides `F`. -/
theorem cyclotomic_mul_pow_dvd_comp_X_pow_pow_iff (hq : q.Prime) {s : ℕ} (hs : ¬ q ∣ s)
    {i j : ℕ} (hji : j ≤ i) (F : ℤ[X]) :
    cyclotomic (s * q ^ j) ℤ ∣ F.comp (X ^ q ^ i) ↔ cyclotomic s ℤ ∣ F := by
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun h0 => hs (h0 ▸ dvd_zero q)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
  have e : F.comp (X ^ q ^ (j + k)) = (F.comp (X ^ q ^ k)).comp (X ^ q ^ j) := by
    rw [comp_assoc, X_pow_comp, ← pow_mul, ← pow_add]
  rw [e, mul_comm, cyclotomic_pow_mul_dvd_comp_X_pow_pow_iff hq hs1,
    cyclotomic_dvd_comp_X_pow_pow_iff_of_not_dvd hq hs]

/-! ### Divisors of `p^a q^b` and periods from cyclotomic factors -/

/-- A divisor of `p^a q^b` (`p ≠ q` primes) is `p^i q^j` with `i ≤ a`, `j ≤ b`. -/
theorem exists_eq_pow_mul_pow_of_dvd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b d : ℕ}
    (hd : d ∣ p ^ a * q ^ b) : ∃ i ≤ a, ∃ j ≤ b, d = p ^ i * q ^ j := by
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq)
  obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p ^ a))
  obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right d (q ^ b))
  refine ⟨i, hi, j, hj, ?_⟩
  rw [← hgi, ← hgj, ← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hd]

theorem natCast_ne_zero_of_lt [NeZero M] {x : ℕ} (hx : 0 < x) (hxM : x < M) :
    ((x : ℕ) : ZMod M) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hx h) (not_le.mpr hxM)

/-- On `p^a q^b` pulses (`a ≥ 1`), a set whose mask is divisible by `Φ_{p^a q^j}` for every
`j ≤ b` repeats after `p^(a-1) q^b` pulses (Amiot's Thm 3.28). -/
theorem vadd_eq_self_of_cyclotomic_top (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ}
    (ha : 1 ≤ a) [NeZero M] (hM : M = p ^ a * q ^ b) {B : Finset (ZMod M)}
    (h : ∀ j ≤ b, cyclotomic (p ^ a * q ^ j) ℤ ∣ setMaskPoly B) :
    ((p ^ (a - 1) * q ^ b : ℕ) : ZMod M) +ᵥ B = B := by
  apply vadd_eq_self_of_forall_cyclotomic_dvd
  intro ξ hξ
  have hg : Nat.gcd ξ.val M ∣ M := Nat.gcd_dvd_right _ _
  have hdM : M / Nat.gcd ξ.val M ∣ p ^ a * q ^ b := hM ▸ Nat.div_dvd_of_dvd hg
  obtain ⟨i, hi, j, hj, hd⟩ := exists_eq_pow_mul_pow_of_dvd hp hq hpq hdM
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [hd]
    exact h j hj
  · exfalso
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have h1 : M / Nat.gcd ξ.val M ∣ p ^ (a - 1) * q ^ b := by
      rw [hd]
      exact mul_dvd_mul (pow_dvd_pow p (by omega)) (pow_dvd_pow q hj)
    calc M = M / Nat.gcd ξ.val M * Nat.gcd ξ.val M := (Nat.div_mul_cancel hg).symm
      _ ∣ p ^ (a - 1) * q ^ b * ξ.val := mul_dvd_mul h1 (Nat.gcd_dvd_left _ _)

/-- The same with the primes exchanged: every `Φ_{p^i q^b}` gives the period `p^a q^(b-1)`. -/
theorem vadd_eq_self_of_cyclotomic_top' (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ}
    (hb : 1 ≤ b) [NeZero M] (hM : M = p ^ a * q ^ b) {B : Finset (ZMod M)}
    (h : ∀ i ≤ a, cyclotomic (p ^ i * q ^ b) ℤ ∣ setMaskPoly B) :
    ((p ^ a * q ^ (b - 1) : ℕ) : ZMod M) +ᵥ B = B := by
  have := vadd_eq_self_of_cyclotomic_top hq hp (Ne.symm hpq) hb (hM.trans (mul_comm _ _))
    (B := B) fun i hi => by rw [mul_comm]; exact h i hi
  rwa [mul_comm] at this

/-! ### Case 1: through Tijdeman's dilation -/

/-- If `|F|` divides `p^a` and `Φ_{p^a}` does not divide the mask of `F`, the other voice `E`
repeats after `p^(a-1) q^b` pulses. -/
theorem vadd_eq_self_right_of_not_cyclotomic_dvd_two_primes (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {a b : ℕ} (ha : 1 ≤ a) [NeZero M] (hM : M = p ^ a * q ^ b)
    {F E : Finset (ZMod M)} (h : IsTiling F E) (hcard : F.card ∣ p ^ a)
    (h1 : ¬ cyclotomic (p ^ a) ℤ ∣ setMaskPoly F) :
    ((p ^ (a - 1) * q ^ b : ℕ) : ZMod M) +ᵥ E = E := by
  have hcop : Nat.Coprime (q ^ b) F.card := Nat.Coprime.coprime_dvd_right hcard
    (Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)))
  have hd := h.dilateSetNat_left hcop
  have hcong := X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat
    (h.injOn_dilateSetNat_left hcop)
  have hcycM : ∀ s, s ∣ M → cyclotomic s ℤ ∣ (X ^ M - 1 : ℤ[X]) := fun s hs => by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs, NeZero.ne M⟩)
  have hqp : ¬ q ∣ p ^ a := fun hd' =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd')).symm
  refine vadd_eq_self_of_cyclotomic_top hp hq hpq ha hM fun j hj => ?_
  have hs : p ^ a * q ^ j ∣ M := hM ▸ mul_dvd_mul_left _ (pow_dvd_pow q hj)
  have hs1 : p ^ a * q ^ j ≠ 1 := fun h' =>
    (Nat.one_lt_pow (by omega) hp.one_lt).ne' (Nat.eq_one_of_mul_eq_one_right h')
  refine (hd.cyclotomic_dvd_or hs hs1).resolve_left fun hdil => h1 ?_
  have := dvd_add ((hcycM _ hs).trans hcong) hdil
  rw [sub_add_cancel] at this
  exact (cyclotomic_mul_pow_dvd_comp_X_pow_pow_iff hq hqp hj _).mp this

/-! ### Case 3: induction on `a + b` -/

/-- The claim proved by induction on `n = a + b` (case 3): on `p^a q^b` pulses, if `|F|`
divides `p^a`, `Φ_{p^a}` divides the mask of `F` and some `Φ_{p^a q^j}` (`1 ≤ j ≤ b`) does not,
then `E` repeats after `p^a q^(b-1)` pulses. -/
def KeyStatementTwoPrimes (p q n : ℕ) : Prop :=
  ∀ a b : ℕ, a + b = n → ∀ M : ℕ, M = p ^ a * q ^ b → ∀ F E : Finset (ZMod M), IsTiling F E →
    F.card ∣ p ^ a → cyclotomic (p ^ a) ℤ ∣ setMaskPoly F →
    (∃ j, 1 ≤ j ∧ j ≤ b ∧ ¬ cyclotomic (p ^ a * q ^ j) ℤ ∣ setMaskPoly F) →
    ((p ^ a * q ^ (b - 1) : ℕ) : ZMod M) +ᵥ E = E

/-- The step, for voices through `0` (`a ≥ 1`). -/
theorem keyStatementTwoPrimes_aux (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {n : ℕ}
    (ih : ∀ m < n, KeyStatementTwoPrimes p q m) {a b : ℕ} (hab : a + b = n) (ha1 : 1 ≤ a)
    [NeZero M] (hM : M = p ^ a * q ^ b) {F E : Finset (ZMod M)} (h : IsTiling F E)
    (hcard : F.card ∣ p ^ a) (h1 : cyclotomic (p ^ a) ℤ ∣ setMaskPoly F)
    (hj : ∃ j, 1 ≤ j ∧ j ≤ b ∧ ¬ cyclotomic (p ^ a * q ^ j) ℤ ∣ setMaskPoly F)
    (hF0 : (0 : ZMod M) ∈ F) (hE0 : (0 : ZMod M) ∈ E) :
    ((p ^ a * q ^ (b - 1) : ℕ) : ZMod M) +ᵥ E = E := by
  obtain ⟨j, hj1, hjb, hjF⟩ := hj
  have hb1 : 1 ≤ b := hj1.trans hjb
  have hpa : p * p ^ (a - 1) = p ^ a := by rw [← pow_succ', show a - 1 + 1 = a by omega]
  have hqb : q * q ^ (b - 1) = q ^ b := by rw [← pow_succ', show b - 1 + 1 = b by omega]
  have hpM : p ∣ M := ⟨p ^ (a - 1) * q ^ b, by rw [hM, ← mul_assoc, hpa]⟩
  have hqM : q ∣ M := ⟨p ^ a * q ^ (b - 1), by rw [hM, mul_left_comm, hqb]⟩
  have hMp : M / p = p ^ (a - 1) * q ^ b := by
    rw [hM, ← hpa, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hMq : M / q = p ^ a * q ^ (b - 1) := by
    rw [hM, ← hqb, mul_left_comm, Nat.mul_div_cancel_left _ hq.pos]
  have hqp : ¬ q ∣ p ^ a := fun hd' =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd')).symm
  -- one voice alone: the entries are the whole pulse cycle
  by_cases hF1 : F.card = 1
  · have hEc : E.card = M := by
      have := h.card_mul_card
      rw [hF1, one_mul] at this
      exact this
    have hEu : E = Finset.univ := Finset.eq_univ_of_card E (by rw [hEc, ZMod.card])
    rw [hEu]
    exact Finset.eq_univ_of_card _ (by rw [Finset.card_vadd_finset, Finset.card_univ])
  have hF1' : 1 < F.card := by
    have := h.nonempty_left.card_pos
    omega
  have hE1' : 1 < E.card := by
    by_contra hc
    have hE1 : E.card = 1 := by
      have := h.nonempty_right.card_pos
      omega
    have hFc := h.card_mul_card
    rw [hE1, mul_one] at hFc
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hcard
    rw [hFc, hM] at hle
    have : 1 < q ^ b := Nat.one_lt_pow (by omega) hq.one_lt
    nlinarith [pow_pos hp.pos a]
  rcases sands_subgroup_of_two_primes hp hq hM h hF1' hE1' hF0 hE0 with hF | hF | hE | hE
  · -- `F ⊆ pℤ`: contract `F`, slice `E`
    have : NeZero (M / p) := ⟨by rw [hMp]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
    have hmask := setMaskPoly_eq_comp_X_pow_subgroupContract hp hpM hF
    have hti : ∀ ν < p, IsTiling (subgroupContract p F) (cosetSlice p ν E) :=
      fun ν hν => h.cosetSlice_of_subset_grid hp hpM hF hν
    have h1' : cyclotomic (p ^ (a - 1)) ℤ ∣ setMaskPoly (subgroupContract p F) :=
      (cyclotomic_mul_dvd_comp_X_pow_iff hp
        (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) _).mp
        (by rw [← hmask, hpa]; exact h1)
    have hj' : ¬ cyclotomic (p ^ (a - 1) * q ^ j) ℤ ∣
        setMaskPoly (subgroupContract p F) := by
      intro hd
      apply hjF
      rw [hmask]
      have := cyclotomic_mul_dvd_comp_X_pow_of_dvd hp hd
      rwa [← mul_assoc, hpa] at this
    have hcard' : (subgroupContract p F).card ∣ p ^ (a - 1) := by
      rw [card_subgroupContract_of_subset_grid hp hpM hF]
      have hd : F.card ∣ p ^ (a - 1) * q ^ b := by
        have := ((hti 0 hp.pos).card_mul_card).trans hMp
        rw [card_subgroupContract_of_subset_grid hp hpM hF] at this
        exact Dvd.intro _ this
      have hcop : Nat.Coprime F.card (q ^ b) := Nat.Coprime.coprime_dvd_left hcard
        (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq))
      exact hcop.dvd_of_dvd_mul_right hd
    have hper : ∀ ν < p, ((p ^ (a - 1) * q ^ (b - 1) : ℕ) : ZMod (M / p)) +ᵥ
        cosetSlice p ν E = cosetSlice p ν E := fun ν hν =>
      ih (a - 1 + b) (by omega) (a - 1) b rfl (M / p) hMp _ _ (hti ν hν) hcard' h1'
        ⟨j, hj1, hjb, hj'⟩
    have := vadd_eq_self_of_cosetSlice hp hpM hper
    rwa [← mul_assoc, hpa] at this
  · -- `F ⊆ qℤ`: contract `F`, slice `E`; here `j ≥ 2`
    have : NeZero (M / q) := ⟨by rw [hMq]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
    have hmask := setMaskPoly_eq_comp_X_pow_subgroupContract hq hqM hF
    have hti : ∀ ν < q, IsTiling (subgroupContract q F) (cosetSlice q ν E) :=
      fun ν hν => h.cosetSlice_of_subset_grid hq hqM hF hν
    have h1' : cyclotomic (p ^ a) ℤ ∣ setMaskPoly (subgroupContract q F) :=
      (cyclotomic_dvd_comp_X_pow_iff_of_not_dvd hq hqp _).mp (by rw [← hmask]; exact h1)
    have hj2 : 2 ≤ j := by
      by_contra hlt
      obtain rfl : j = 1 := by omega
      apply hjF
      rw [hmask, pow_one, mul_comm]
      exact cyclotomic_mul_dvd_comp_X_pow_of_dvd hq h1'
    have hj' : ¬ cyclotomic (p ^ a * q ^ (j - 1)) ℤ ∣ setMaskPoly (subgroupContract q F) := by
      intro hd
      apply hjF
      rw [hmask]
      have := cyclotomic_mul_dvd_comp_X_pow_of_dvd hq hd
      rwa [mul_left_comm, ← pow_succ', show j - 1 + 1 = j by omega] at this
    have hcard' : (subgroupContract q F).card ∣ p ^ a := by
      rw [card_subgroupContract_of_subset_grid hq hqM hF]
      exact hcard
    have hper : ∀ ν < q, ((p ^ a * q ^ (b - 1 - 1) : ℕ) : ZMod (M / q)) +ᵥ
        cosetSlice q ν E = cosetSlice q ν E := fun ν hν =>
      ih (a + (b - 1)) (by omega) a (b - 1) rfl (M / q) hMq _ _ (hti ν hν) hcard' h1'
        ⟨j - 1, by omega, by omega, hj'⟩
    have := vadd_eq_self_of_cosetSlice hq hqM hper
    rwa [mul_left_comm, ← pow_succ', show b - 1 - 1 + 1 = b - 1 by omega] at this
  · -- `E ⊆ pℤ`: contract `E`, slice `F`
    have : NeZero (M / p) := ⟨by rw [hMp]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
    have hti : ∀ ν < p, IsTiling (subgroupContract p E) (cosetSlice p ν F) :=
      fun ν hν => h.symm.cosetSlice_of_subset_grid hp hpM hE hν
    have hper : ((p ^ (a - 1) * q ^ (b - 1) : ℕ) : ZMod (M / p)) +ᵥ subgroupContract p E =
        subgroupContract p E := by
      rcases Nat.lt_or_ge a 2 with ha2 | ha2
      · -- `a = 1`: the slices of `F` are single pulses, the contraction of `E` is everything
        have hFp : F.card = p := by
          obtain ⟨μ, hμ, hμeq⟩ := (Nat.dvd_prime_pow hp).mp hcard
          rcases Nat.eq_zero_or_pos μ with h0 | h0
          · exact absurd (by rw [hμeq, h0, pow_zero]) hF1
          · rw [hμeq, show μ = 1 by omega, pow_one]
        have hc0 : (cosetSlice p 0 F).card = 1 := by
          rw [h.symm.card_cosetSlice_of_subset_grid hp hpM hE hp.pos, hFp, Nat.div_self hp.pos]
        have hEc := (hti 0 hp.pos).card_mul_card
        rw [hc0, mul_one] at hEc
        have hEu : subgroupContract p E = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hEc, ZMod.card])
        rw [hEu]
        exact Finset.eq_univ_of_card _ (by rw [Finset.card_vadd_finset, Finset.card_univ])
      · obtain ⟨ν, hν, hnot⟩ : ∃ ν < p,
            ¬ cyclotomic (p ^ (a - 1) * q ^ j) ℤ ∣ setMaskPoly (cosetSlice p ν F) := by
          by_contra hall
          apply hjF
          have hall' : ∀ ν < p,
              cyclotomic (p ^ (a - 1) * q ^ j) ℤ ∣ setMaskPoly (cosetSlice p ν F) :=
            fun ν hν => by_contra fun hn => hall ⟨ν, hν, hn⟩
          have hsum : cyclotomic (p * (p ^ (a - 1) * q ^ j)) ℤ ∣ setMaskPoly F := by
            rw [setMaskPoly_eq_sum_cosetSlice hp hpM F]
            exact Finset.dvd_sum fun ν hν => dvd_mul_of_dvd_right
              (cyclotomic_mul_dvd_comp_X_pow_of_dvd hp (hall' ν (Finset.mem_range.mp hν))) _
          rwa [← mul_assoc, hpa] at hsum
        have h1' : cyclotomic (p * p ^ (a - 1)) ℤ ∣ setMaskPoly F := by
          rw [hpa]
          exact h1
        have hsl : cyclotomic (p ^ (a - 1)) ℤ ∣ setMaskPoly (cosetSlice p ν F) :=
          cyclotomic_dvd_setMaskPoly_cosetSlice hp hpM (dvd_pow_self p (by omega)) h1' hν
        have hcardν : (cosetSlice p ν F).card ∣ p ^ (a - 1) := by
          rw [h.symm.card_cosetSlice_of_subset_grid hp hpM hE hν]
          obtain ⟨μ, hμ, hμeq⟩ := (Nat.dvd_prime_pow hp).mp hcard
          have hμ0 : μ ≠ 0 := by
            rintro rfl
            exact hF1 (by rw [hμeq, pow_zero])
          obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + 1 := ⟨μ - 1, by omega⟩
          rw [hμeq, pow_succ, Nat.mul_div_cancel _ hp.pos]
          exact pow_dvd_pow p (by omega)
        exact ih (a - 1 + b) (by omega) (a - 1) b rfl (M / p) hMp _ _ (hti ν hν).symm hcardν hsl
          ⟨j, hj1, hjb, hnot⟩
    have := vadd_eq_self_of_subgroupContract hp hpM hE hper
    rwa [← mul_assoc, hpa] at this
  · -- `E ⊆ qℤ`: then `q` would divide `|F|`
    exfalso
    have : NeZero (M / q) := ⟨by rw [hMq]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
    have ht := h.symm.cosetSlice_of_subset_grid hq hqM hE hq.pos
    have hc := ht.card_mul_card
    rw [card_subgroupContract_of_subset_grid hq hqM hE] at hc
    have hMq' : q * (M / q) = M := Nat.mul_div_cancel' hqM
    have hmul : F.card * E.card = q * (cosetSlice q 0 F).card * E.card := by
      calc F.card * E.card = M := h.card_mul_card
        _ = q * (M / q) := hMq'.symm
        _ = q * (E.card * (cosetSlice q 0 F).card) := by rw [hc]
        _ = q * (cosetSlice q 0 F).card * E.card := by ring
    have hFq : F.card = q * (cosetSlice q 0 F).card :=
      Nat.eq_of_mul_eq_mul_right h.nonempty_right.card_pos hmul
    exact hqp ((Dvd.intro _ hFq.symm).trans hcard)

theorem keyStatementTwoPrimes (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    KeyStatementTwoPrimes p q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab M hM F E h hcard h1 hj
  have : NeZero M := ⟨by rw [hM]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exfalso
    rw [pow_zero, cyclotomic_one] at h1
    obtain ⟨G, hG⟩ := h1
    have h0 := congrArg (Polynomial.eval 1) hG
    rw [eval_one_setMaskPoly, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul] at h0
    have := h.nonempty_left.card_pos
    omega
  obtain ⟨x, hx⟩ := h.nonempty_left
  obtain ⟨y, hy⟩ := h.nonempty_right
  have hpaM : p ^ a ∣ M := ⟨q ^ b, hM⟩
  have hpa1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
  have hF0 : (0 : ZMod M) ∈ (-x) +ᵥ F :=
    Finset.mem_vadd_finset.mpr ⟨x, hx, by rw [vadd_eq_add, neg_add_cancel]⟩
  have hE0 : (0 : ZMod M) ∈ (-y) +ᵥ E :=
    Finset.mem_vadd_finset.mpr ⟨y, hy, by rw [vadd_eq_add, neg_add_cancel]⟩
  obtain ⟨j, hj1, hjb, hjF⟩ := hj
  have hsM : p ^ a * q ^ j ∣ M := hM ▸ mul_dvd_mul_left _ (pow_dvd_pow q hjb)
  have hs1 : 1 < p ^ a * q ^ j := lt_of_lt_of_le hpa1 (Nat.le_mul_of_pos_right _ (pow_pos hq.pos j))
  have key := keyStatementTwoPrimes_aux hp hq hpq ih hab ha hM
    ((h.vadd_left (-x)).vadd_right (-y))
    (by rwa [Finset.card_vadd_finset])
    (by rwa [cyclotomic_dvd_setMaskPoly_vadd_iff _ _ hpaM hpa1])
    ⟨j, hj1, hjb, by rwa [cyclotomic_dvd_setMaskPoly_vadd_iff _ _ hsM hs1]⟩ hF0 hE0
  set c : ZMod M := ((p ^ a * q ^ (b - 1) : ℕ) : ZMod M)
  calc c +ᵥ E = c +ᵥ (y +ᵥ ((-y) +ᵥ E)) := by rw [vadd_neg_vadd]
    _ = (c + y) +ᵥ ((-y) +ᵥ E) := (add_vadd c y _).symm
    _ = (y + c) +ᵥ ((-y) +ᵥ E) := by rw [add_comm c y]
    _ = y +ᵥ (c +ᵥ ((-y) +ᵥ E)) := add_vadd y c _
    _ = E := by rw [key, vadd_neg_vadd]

/-! ### The theorem -/

/-- **Sands' Thm 2 for two primes.** On `p^a q^b` pulses (`p ≠ q` primes, more than one pulse),
if the rhythm `F` has a number of onsets dividing `p^a`, the rhythm or the entries repeat. -/
theorem isPeriodic_or_of_card_dvd_prime_pow (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a b : ℕ} (hM : M = p ^ a * q ^ b) (hM1 : 1 < M) {F E : Finset (ZMod M)}
    (h : IsTiling F E) (hcard : F.card ∣ p ^ a) : IsPeriodic F ∨ IsPeriodic E := by
  have : NeZero M := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · right
    have hF1 : F.card = 1 := by
      rw [pow_zero] at hcard
      exact Nat.dvd_one.mp hcard
    have hEc : E.card = M := by
      have := h.card_mul_card
      rw [hF1, one_mul] at this
      exact this
    have hEu : E = Finset.univ := Finset.eq_univ_of_card E (by rw [hEc, ZMod.card])
    refine ⟨((1 : ℕ) : ZMod M), natCast_ne_zero_of_lt one_pos hM1, ?_⟩
    rw [hEu]
    exact Finset.eq_univ_of_card _ (by rw [Finset.card_vadd_finset, Finset.card_univ])
  have hlt1 : p ^ (a - 1) * q ^ b < M := by
    rw [hM]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega))
      (pow_pos hq.pos b)
  have hc1 := natCast_ne_zero_of_lt (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hlt1
  by_cases h1 : cyclotomic (p ^ a) ℤ ∣ setMaskPoly F
  · by_cases hall : ∀ j ≤ b, cyclotomic (p ^ a * q ^ j) ℤ ∣ setMaskPoly F
    · exact Or.inl ⟨_, hc1, vadd_eq_self_of_cyclotomic_top hp hq hpq ha hM hall⟩
    · push Not at hall
      obtain ⟨j, hjb, hjF⟩ := hall
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [pow_zero, mul_one] at hjF
          exact absurd h1 hjF
        · exact hj
      have hlt2 : p ^ a * q ^ (b - 1) < M := by
        rw [hM]
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (by omega))
          (pow_pos hp.pos a)
      exact Or.inr ⟨_, natCast_ne_zero_of_lt (Nat.mul_pos (pow_pos hp.pos _)
        (pow_pos hq.pos _)) hlt2, keyStatementTwoPrimes hp hq hpq (a + b) a b rfl M hM F E h
          hcard h1 ⟨j, hj1, hjb, hjF⟩⟩
  · exact Or.inr ⟨_, hc1,
      vadd_eq_self_right_of_not_cyclotomic_dvd_two_primes hp hq hpq ha hM h hcard h1⟩

end TilingCanons
