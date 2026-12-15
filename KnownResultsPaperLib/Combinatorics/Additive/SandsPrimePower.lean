module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import KnownResultsPaperLib.Combinatorics.Additive.GoodClocksSquares

/-!
# Sands' Thm 2 on any pulse cycle

A. D. Sands, *On the factorisation of finite abelian groups*, Acta Math. Acad. Sci. Hungar. 8
(1957) 65–86, Thm 2 p. 69: if a finite cyclic group is a direct sum `F ⊕ E` and `|F|` is a power
of a prime `p`, then `F` or `E` is periodic. `SandsTwoPrimes.lean` proves it when the cycle has
`p^a q^b` pulses; `isPeriodic_or_isPeriodic_of_card_dvd_prime_pow` proves it for every cycle
`N = p^a n` (`p ∤ n`). The steps:

1. `vadd_eq_self_right_of_not_cyclotomic_dvd_of_coprime`: if `|F|` divides `p^a` and `Φ_{p^a}`
   does not divide the mask of `F`, then `E` repeats after `N/p` pulses (Tijdeman's dilation by
   `n`, `cyclotomic_mul_dvd_comp_X_pow_iff_of_coprime`, and Amiot's Thm 3.28 through
   `vadd_eq_self_of_forall_cyclotomic_top`).
2. `injOn_mod_prime_pow`: the onsets of `F` have distinct residues modulo `p^a`; with
   `Φ_{p^a} ∣ F`, these residues form cosets of the subgroup of order `p`
   (`exists_mem_mod_eq_add`, PaperLib's prime-power fibre decomposition).
3. `cyclotomic_dvd_right_of_not_mod_eq`: if two onsets of `F` whose residues modulo `p^a` differ
   by a multiple of `p^(a-1)` are not congruent modulo `d` (`d ∣ n`), then `Φ_{p^a d}` divides
   `E`: a discrete Fourier inversion over the dilations `r ≡ 1 (mod p^a)`
   (`cyclotomic_dvd_setMaskPoly_filter_of_forall_comp`, at `ζ ω` in `ℂ`), with Sands' Thm 1
   (p. 67) as Galois invariance (`cyclotomic_dvd_comp_X_pow_iff_of_coprime`).
4. `setWeight_add_setWeight_sub_sub`: so the mixed difference of `E` along `N/p` and `p^a u`
   vanishes, `u` being the gcd of `n` and of the differences of step 3.
5. `vadd_eq_self_of_mixed`: a count modulo `p` then makes `E` repeat after `p^a u` (or `F` after
   `N/p` when `u = n`).

Steps 4 and 5 are ours and replace Sands' Lemma 2 (p. 68) and his count (pp. 72–73): on each
coset of the subgroup of order `p · n/u`, a vanishing mixed difference makes `E` invariant under
one of the two factors, and the pairs of the tiling over a coset of order `n/u` that meet the
order-`p` kind come in orbits of size `p`.

Built on: Tijdeman's dilation `ZMod.IsTiling.dilateSetNat_left` and the scaling congruence
`ZMod.X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat` (PaperLib,
`SubgroupReduction.lean`; AI-written, agent-reviewed; Coven–Meyerowitz, J. Algebra 212 (1999),
Lemma 2.5 p. 7), the prime-power fibre decomposition
`ZMod.cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp_prime_pow` (PaperLib,
`TwoPrimeCyclotomic.lean`), and Amiot's Thm 3.28 (E. Amiot, *Music Through Fourier Space*,
Springer 2016, p. 67) through `vadd_eq_self_of_forall_cyclotomic_dvd`.
-/

@[expose] public section

open scoped Pointwise
open Polynomial

namespace TilingCanons

open ZMod

variable {N p : ℕ}

/-- For `s` prime to `n` and `e ∣ n`: `Φ_{s e}` divides `F(X^n)` exactly when `Φ_s` divides `F`. -/
theorem cyclotomic_mul_dvd_comp_X_pow_iff_of_coprime {s : ℕ} :
    ∀ (n : ℕ), 1 ≤ n → Nat.Coprime s n → ∀ {e : ℕ}, e ∣ n → ∀ (F : ℤ[X]),
      cyclotomic (s * e) ℤ ∣ F.comp (X ^ n) ↔ cyclotomic s ℤ ∣ F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hsn e he F
    rcases eq_or_lt_of_le hn with rfl | hn1
    · rw [Nat.dvd_one.mp he, mul_one, pow_one, comp_X]
    obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨i, n', hqn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) q
      hq.ne_one
    have hn'0 : n' ≠ 0 := by rintro rfl; simp at hn
    have hi : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact absurd (by simpa using hqn) hqn'
      · exact hi
    have hcop : Nat.Coprime (q ^ i) n' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqn')
    -- split `e` into its `q`-part and the rest
    have he' : e = Nat.gcd e (q ^ i) * Nat.gcd e n' := by
      rw [← Nat.Coprime.gcd_mul e hcop, Nat.gcd_eq_left he]
    obtain ⟨j, hji, hj⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right e (q ^ i))
    set e' := Nat.gcd e n' with he'_def
    have hqs : ¬ q ∣ s := fun h => hq.ne_one
      ((Nat.Coprime.coprime_dvd_left h hsn).eq_one_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) n'))
    have hqe' : ¬ q ∣ e' := fun h => hqn' (h.trans (Nat.gcd_dvd_right _ _))
    have hqse' : ¬ q ∣ s * e' := fun h => (hq.dvd_mul.mp h).elim hqs hqe'
    have hcomp : F.comp (X ^ (q ^ i * n')) = (F.comp (X ^ n')).comp (X ^ q ^ i) := by
      rw [comp_assoc, X_pow_comp, ← pow_mul, mul_comm]
    have hse : s * e = s * e' * q ^ j := by rw [he', hj]; ring
    rw [hse, hcomp, cyclotomic_mul_pow_dvd_comp_X_pow_pow_iff hq hqse' hji]
    have hlt : n' < q ^ i * n' := by
      have : 1 < q ^ i := Nat.one_lt_pow (by omega) hq.one_lt
      nlinarith [Nat.pos_of_ne_zero hn'0]
    exact ih n' hlt (Nat.pos_of_ne_zero hn'0) (Nat.Coprime.coprime_dvd_right
      (dvd_mul_left n' _) hsn) (Nat.gcd_dvd_right _ _) F

/-- On `N = p^a n` pulses (`p ∤ n`, `a ≥ 1`), a set whose mask is divisible by `Φ_{p^a e}` for
every `e ∣ n` repeats after `N/p = p^(a-1) n` pulses (Amiot's Thm 3.28). -/
theorem vadd_eq_self_of_forall_cyclotomic_top (hp : p.Prime) {a n : ℕ} (ha : 1 ≤ a)
    (hpn : ¬ p ∣ n) [NeZero N] (hN : N = p ^ a * n) {B : Finset (ZMod N)}
    (h : ∀ e, e ∣ n → cyclotomic (p ^ a * e) ℤ ∣ setMaskPoly B) :
    ((p ^ (a - 1) * n : ℕ) : ZMod N) +ᵥ B = B := by
  apply vadd_eq_self_of_forall_cyclotomic_dvd
  intro ξ hξ
  have hg : Nat.gcd ξ.val N ∣ N := Nat.gcd_dvd_right _ _
  set D := N / Nat.gcd ξ.val N with hD
  have hDN : D ∣ p ^ a * n := hN ▸ Nat.div_dvd_of_dvd hg
  have hcop : Nat.Coprime (p ^ a) n := Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn)
  have hsplit : D = Nat.gcd D (p ^ a) * Nat.gcd D n := by
    rw [← Nat.Coprime.gcd_mul D hcop, Nat.gcd_eq_left hDN]
  obtain ⟨i, hi, hpi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right D (p ^ a))
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [hsplit, hpi]
    exact h _ (Nat.gcd_dvd_right _ _)
  · exfalso
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have h1 : D ∣ p ^ (a - 1) * n := by
      rw [hsplit, hpi]
      exact mul_dvd_mul (pow_dvd_pow p (by omega)) (Nat.gcd_dvd_right _ _)
    calc N = D * Nat.gcd ξ.val N := (Nat.div_mul_cancel hg).symm
      _ ∣ p ^ (a - 1) * n * ξ.val := mul_dvd_mul h1 (Nat.gcd_dvd_left _ _)

/-- Tijdeman's dilation, read on cyclotomic factors: if `F ⊕ E` tiles `ℤ/N`, `r` is prime to
`|F|` and `Φ_D` (`D ∣ N`, `D ≠ 1`) does not divide `F(X^r)`, then `Φ_D` divides the mask of
`E`. -/
theorem cyclotomic_dvd_right_of_not_dvd_comp [NeZero N] {F E : Finset (ZMod N)}
    (h : IsTiling F E) {r : ℕ} (hr : Nat.Coprime r F.card) {D : ℕ} (hD : D ∣ N) (hD1 : D ≠ 1)
    (hnot : ¬ cyclotomic D ℤ ∣ (setMaskPoly F).comp (X ^ r)) :
    cyclotomic D ℤ ∣ setMaskPoly E := by
  have hd := h.dilateSetNat_left hr
  have hcong := X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat
    (h.injOn_dilateSetNat_left hr)
  have hcycN : cyclotomic D ℤ ∣ (X ^ N - 1 : ℤ[X]) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hD, NeZero.ne N⟩)
  refine (hd.cyclotomic_dvd_or hD hD1).resolve_left fun hdil => hnot ?_
  have := dvd_add (hcycN.trans hcong) hdil
  rwa [sub_add_cancel] at this

/-- **Case 1 on any cycle.** On `N = p^a n` pulses (`p ∤ n`, `a ≥ 1`), if `|F|` divides `p^a`
and `Φ_{p^a}` does not divide the mask of `F`, the other voice `E` repeats after `N/p` pulses. -/
theorem vadd_eq_self_right_of_not_cyclotomic_dvd_of_coprime (hp : p.Prime) {a n : ℕ} (ha : 1 ≤ a)
    (hpn : ¬ p ∣ n) [NeZero N] (hN : N = p ^ a * n) {F E : Finset (ZMod N)} (h : IsTiling F E)
    (hcard : F.card ∣ p ^ a) (h1 : ¬ cyclotomic (p ^ a) ℤ ∣ setMaskPoly F) :
    ((p ^ (a - 1) * n : ℕ) : ZMod N) +ᵥ E = E := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 => hpn (h0 ▸ dvd_zero p)
  have hcop : Nat.Coprime n F.card := Nat.Coprime.coprime_dvd_right hcard
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm)
  have hsn : Nat.Coprime (p ^ a) n := Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn)
  refine vadd_eq_self_of_forall_cyclotomic_top hp ha hpn hN fun e he => ?_
  have hs : p ^ a * e ∣ N := hN ▸ mul_dvd_mul_left _ he
  have hs1 : p ^ a * e ≠ 1 := fun h' =>
    (Nat.one_lt_pow (by omega) hp.one_lt).ne' (Nat.eq_one_of_mul_eq_one_right h')
  exact cyclotomic_dvd_right_of_not_dvd_comp h hcop hs hs1 fun hdvd => h1
    ((cyclotomic_mul_dvd_comp_X_pow_iff_of_coprime n hn hsn he
      _).mp hdvd)

/-- On `N = p^a n` pulses (`p ∤ n`), a voice `F` with a number of onsets dividing `p^a` that
tiles has distinct residues modulo `p^a` (Tijdeman's dilation by an `r ≡ 1 (mod p^a)`,
`r ≡ 0 (mod n)`; Sands proves it another way, p. 70). -/
theorem injOn_mod_prime_pow (hp : p.Prime) {a n : ℕ} (hpn : ¬ p ∣ n) [NeZero N]
    (hN : N = p ^ a * n) {F E : Finset (ZMod N)} (h : IsTiling F E) (hcard : F.card ∣ p ^ a) :
    Set.InjOn (fun x : ZMod N => x.val % p ^ a) F := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcop : Nat.Coprime n (p ^ a) := Nat.Coprime.pow_right _
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm
  set k := ((n : ZMod (p ^ a))⁻¹).val
  have hr1 : ((n * k : ℕ) : ZMod (p ^ a)) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one n hcop]
  have hrc : Nat.Coprime (n * k) (p ^ a) :=
    (ZMod.isUnit_iff_coprime (n * k) (p ^ a)).mp (by rw [hr1]; exact isUnit_one)
  have hrF : Nat.Coprime (n * k) F.card := Nat.Coprime.coprime_dvd_right hcard hrc
  intro x hx y hy hxy
  apply h.injOn_dilateSetNat_left hrF hx hy
  simp only
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff]
  have key : n * k * x.val ≡ n * k * y.val [MOD p ^ a * n] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn))).mp ⟨Nat.ModEq.mul_left _ hxy, ?_⟩
  · rwa [← hN] at key
  · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right n k) _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right n k) _)).symm

/-- Galois invariance of cyclotomic factors: for `c ≥ 1` prime to `D`, `Φ_D` divides `F(X^c)`
exactly when it divides `F`. With the Chinese remainder theorem this is Sands' Thm 1 (p. 67) in
the form his proofs use it. -/
theorem cyclotomic_dvd_comp_X_pow_iff_of_coprime {D : ℕ} :
    ∀ c : ℕ, 1 ≤ c → Nat.Coprime c D → ∀ F : ℤ[X],
      cyclotomic D ℤ ∣ F.comp (X ^ c) ↔ cyclotomic D ℤ ∣ F := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc hcD F
    rcases eq_or_lt_of_le hc with rfl | hc1
    · rw [pow_one, comp_X]
    obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
    obtain ⟨c', rfl⟩ := hqc
    have hc'0 : c' ≠ 0 := by rintro rfl; simp at hc
    have hqD : ¬ q ∣ D := fun h => hq.ne_one
      ((Nat.Coprime.coprime_dvd_left (dvd_mul_right q c') hcD).eq_one_of_dvd h)
    have hcomp : F.comp (X ^ (q * c')) = (F.comp (X ^ c')).comp (X ^ q) := by
      rw [comp_assoc, X_pow_comp, ← pow_mul, mul_comm]
    rw [hcomp, cyclotomic_dvd_comp_X_pow_iff_of_not_dvd hq hqD]
    have hlt : c' < q * c' := by
      have := hq.one_lt
      nlinarith [Nat.pos_of_ne_zero hc'0]
    exact ih c' hlt (Nat.pos_of_ne_zero hc'0)
      (Nat.Coprime.coprime_dvd_left (dvd_mul_left c' q) hcD) F

/-- A dilation by `r` (injective on `A`, `r ≥ 1` prime to `D`, `D ∣ N`) keeps the cyclotomic
factor `Φ_D` of a mask. -/
theorem cyclotomic_dvd_setMaskPoly_dilateSetNat_iff [NeZero N] {r D : ℕ} (hr : 1 ≤ r)
    (hrD : Nat.Coprime r D) (hD : D ∣ N) {A : Finset (ZMod N)}
    (hinj : Set.InjOn (fun a : ZMod N => (r : ZMod N) * a) A) :
    cyclotomic D ℤ ∣ setMaskPoly (dilateSetNat r A) ↔ cyclotomic D ℤ ∣ setMaskPoly A := by
  have hcong := X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat hinj
  have hcycN : cyclotomic D ℤ ∣ (X ^ N - 1 : ℤ[X]) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hD, NeZero.ne N⟩)
  have h1 := hcycN.trans hcong
  rw [← cyclotomic_dvd_comp_X_pow_iff_of_coprime r hr hrD (setMaskPoly A)]
  constructor
  · intro h
    have := dvd_add h1 h
    rwa [sub_add_cancel] at this
  · intro h
    have := dvd_sub h h1
    rwa [sub_sub_cancel] at this

/-- `Φ_m` divides an integer polynomial exactly when a primitive `m`-th root of unity in `ℂ` is
a root of it. -/
theorem cyclotomic_dvd_iff_aeval_eq_zero {m : ℕ} (hm : 0 < m) {η : ℂ} (hη : IsPrimitiveRoot η m)
    (P : ℤ[X]) : cyclotomic m ℤ ∣ P ↔ aeval η P = 0 := by
  rw [cyclotomic_eq_minpoly hη hm]
  exact ⟨fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, minpoly.aeval, zero_mul],
    fun h => minpoly.isIntegrallyClosed_dvd (hη.isIntegral hm) h⟩

/-- **The roots-of-unity step.** Let `L` and `d` be coprime. If `Φ_{L d}` divides `F(X^r)` for
every `r ≡ 1 (mod L)`, then for every residue `z` modulo `d`, `Φ_L` divides the mask of the
onsets of `F` that are `≡ z (mod d)`. (Evaluate at `ζ ω`, `ζ` of order `L` and `ω` of order `d`:
the values `∑ ζ^f ω^{t f}` vanish for every `t`, and a discrete Fourier inversion over `t`
isolates each residue class.) -/
theorem cyclotomic_dvd_setMaskPoly_filter_of_forall_comp [NeZero N] {L d : ℕ} (hL : 0 < L)
    (hd : 0 < d) (hLd : Nat.Coprime L d) {F : Finset (ZMod N)}
    (h : ∀ r : ℕ, r % L = 1 % L → cyclotomic (L * d) ℤ ∣ (setMaskPoly F).comp (X ^ r))
    (z : ℕ) : cyclotomic L ℤ ∣ setMaskPoly (F.filter fun x => x.val % d = z) := by
  classical
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / L)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L hL.ne'
  have hω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hμ : IsPrimitiveRoot (ζ * ω) (L * d) := by
    rw [IsPrimitiveRoot.iff_orderOf, (Commute.all ζ ω).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hζ.eq_orderOf, ← hω.eq_orderOf]; exact hLd), ← hζ.eq_orderOf, ← hω.eq_orderOf]
  rw [cyclotomic_dvd_iff_aeval_eq_zero hL hζ, setMaskPoly_def, map_sum]
  simp only [map_pow, aeval_X]
  rcases le_or_gt d z with hdz | hzd
  · rw [Finset.sum_eq_zero]
    intro x hx
    exact absurd ((Finset.mem_filter.mp hx).2 ▸ Nat.mod_lt _ hd) (not_lt.mpr hdz)
  -- the vanishing sums
  have hS : ∀ t < d, ∑ x ∈ F, ζ ^ x.val * (ω ^ t) ^ x.val = 0 := by
    intro t ht
    obtain ⟨r, hr⟩ := Nat.chineseRemainder hLd 1 t
    have hrL : r % L = 1 % L := hr.1
    have hrd : r % d = t := by rw [hr.2]; exact Nat.mod_eq_of_lt ht
    have h0 := (cyclotomic_dvd_iff_aeval_eq_zero (Nat.mul_pos hL hd) hμ _).mp (h r hrL)
    rw [aeval_comp, setMaskPoly_def, map_sum] at h0
    simp only [map_pow, aeval_X] at h0
    have hζr : ζ ^ r = ζ := by
      have h1 := pow_mod_orderOf ζ 1
      rw [← hζ.eq_orderOf, pow_one] at h1
      rw [← pow_mod_orderOf, ← hζ.eq_orderOf, hrL, h1]
    have hωr : ω ^ r = ω ^ t := by
      rw [← pow_mod_orderOf, ← hω.eq_orderOf, hrd]
    rw [← h0]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, hζr, hωr, mul_pow]
  -- Fourier inversion over `t`
  have hinv : ∑ t ∈ Finset.range d, ω ^ (t * (d - z)) *
      ∑ x ∈ F, ζ ^ x.val * (ω ^ t) ^ x.val = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hS t (Finset.mem_range.mp ht), mul_zero]
  have hgeom : ∀ x : ZMod N, ∑ t ∈ Finset.range d, ω ^ (t * (d - z)) * (ω ^ t) ^ x.val =
      if x.val % d = z then (d : ℂ) else 0 := by
    intro x
    have he : ∀ t : ℕ, ω ^ (t * (d - z)) * (ω ^ t) ^ x.val = (ω ^ (x.val + (d - z))) ^ t := by
      intro t
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    simp only [he]
    have hdvd : d ∣ x.val + (d - z) ↔ x.val % d = z := by
      have hm := Nat.mod_add_div x.val d
      have hml := Nat.mod_lt x.val hd
      set m := x.val % d
      have e : x.val + (d - z) = m + (d - z) + d * (x.val / d) := by omega
      rw [e, Nat.dvd_add_left (dvd_mul_right d _)]
      constructor
      · rintro ⟨c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · have h3 : m + (d - z) < 2 * d := by omega
          nlinarith
      · intro hk
        exact ⟨1, by omega⟩
    split_ifs with hx
    · have h1 : ω ^ (x.val + (d - z)) = 1 := (hω.pow_eq_one_iff_dvd _).mpr (hdvd.mpr hx)
      simp [h1]
    · have h1 : ω ^ (x.val + (d - z)) ≠ 1 := fun h' =>
        hx (hdvd.mp ((hω.pow_eq_one_iff_dvd _).mp h'))
      rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
        zero_div]
  have key : (d : ℂ) * ∑ x ∈ F.filter (fun x => x.val % d = z), ζ ^ x.val = 0 := by
    rw [← hinv, Finset.mul_sum, Finset.sum_filter]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [← mul_assoc, mul_comm _ (ζ ^ x.val), mul_assoc, ← Finset.mul_sum, hgeom x]
    split_ifs <;> ring
  exact (mul_eq_zero.mp key).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

/-- **The coset step.** Let the onsets of `A` have distinct residues modulo `p^a` (`a ≥ 1`), and
let `Φ_{p^a}` divide the mask of `A`. Then, read modulo `p^a`, `A` is kept by the subgroup of
order `p`: for each onset `f` and each `c`, some onset has residue `f + c p^(a-1)`. (PaperLib's
prime-power fibre decomposition.) -/
theorem exists_mem_mod_eq_add [NeZero N] (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a)
    {A : Finset (ZMod N)} (hinj : Set.InjOn (fun x : ZMod N => x.val % p ^ a) A)
    (hA : cyclotomic (p ^ a) ℤ ∣ setMaskPoly A) (c : ℕ) {f : ZMod N} (hf : f ∈ A) :
    ∃ g ∈ A, g.val % p ^ a = (f.val + c * p ^ (a - 1)) % p ^ a := by
  classical
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set S : Finset (ZMod (p ^ a)) := A.image fun x => ((x.val : ℕ) : ZMod (p ^ a)) with hS
  have hinjA : Set.InjOn (fun x : ZMod N => ((x.val : ℕ) : ZMod (p ^ a))) A := by
    intro x hx y hy hxy
    exact hinj hx hy ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hxy)
  -- `Φ_{p^a}` divides the mask of `S`
  have hSdvd : cyclotomic (p ^ a) ℤ ∣ setMaskPoly S := by
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ a : ℕ))
    have hζ : IsPrimitiveRoot ζ (p ^ a) := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
    have hpa : 0 < p ^ a := NeZero.pos _
    have h0 := (cyclotomic_dvd_iff_aeval_eq_zero hpa hζ _).mp hA
    rw [cyclotomic_dvd_iff_aeval_eq_zero hpa hζ, setMaskPoly_def, map_sum,
      Finset.sum_image hinjA, ← h0, setMaskPoly_def, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_pow, aeval_X, ZMod.val_natCast]
    rw [hζ.eq_orderOf, pow_mod_orderOf]
  -- so `S` is kept by the subgroup of order `p`
  obtain ⟨w, hw⟩ := (cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp_prime_pow
    (Nat.primeFactors_prime_pow (by omega) hp) (setWeight S)
    fun x => by rw [setWeight_apply]; split_ifs <;> norm_num).mp
      (by rwa [← setMaskPoly_eq_maskPoly])
  have hper := vadd_eq_self_of_eq_sum_stdFiber hp (dvd_pow_self p (by omega)) w hw
  have hperc : (c • ((p ^ a / p : ℕ) : ZMod (p ^ a))) +ᵥ S = S := by
    induction c with
    | zero => simp
    | succ c ih => rw [succ_nsmul, ← vadd_vadd, hper, ih]
  have hfS : ((f.val : ℕ) : ZMod (p ^ a)) ∈ S := Finset.mem_image.mpr ⟨f, hf, rfl⟩
  have hmem := Finset.vadd_mem_vadd_finset (a := c • ((p ^ a / p : ℕ) : ZMod (p ^ a))) hfS
  rw [hperc] at hmem
  obtain ⟨x, hxA, hx⟩ := Finset.mem_image.mp hmem
  refine ⟨x, hxA, ?_⟩
  have hpd : p ^ a / p = p ^ (a - 1) := by
    rw [show p ^ a = p ^ (a - 1) * p by rw [← pow_succ]; congr 1; omega]
    exact Nat.mul_div_cancel _ hp.pos
  rw [vadd_eq_add, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff',
    hpd, add_comm] at hx
  exact hx

/-- Let the onsets of `F` have distinct residues modulo `p^a` (`a ≥ 1`), and let `Φ_{p^a}` divide
the mask of each class `{x ∈ F : x ≡ z (mod d)}`. Then two onsets whose residues modulo `p^a`
differ by a multiple of `p^(a-1)` are congruent modulo `d`. -/
theorem mod_eq_of_cyclotomic_dvd_filter [NeZero N] (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a)
    {F : Finset (ZMod N)} (hinj : Set.InjOn (fun x : ZMod N => x.val % p ^ a) F) {d : ℕ}
    (h : ∀ z, cyclotomic (p ^ a) ℤ ∣ setMaskPoly (F.filter fun x => x.val % d = z))
    (c : ℕ) {f g : ZMod N} (hf : f ∈ F) (hg : g ∈ F)
    (hfg : g.val % p ^ a = (f.val + c * p ^ (a - 1)) % p ^ a) : g.val % d = f.val % d := by
  classical
  obtain ⟨x, hxA, hx⟩ := exists_mem_mod_eq_add hp ha
    (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ F))) (h (f.val % d)) c
    (Finset.mem_filter.mpr ⟨hf, rfl⟩)
  have hxg : x = g := hinj (Finset.mem_filter.mp hxA).1 hg (by simp only; rw [hx, hfg])
  rw [← hxg]
  exact (Finset.mem_filter.mp hxA).2

/-- **First half of the remaining case.** On `N = p^a n` pulses (`p ∤ n`, `a ≥ 1`), let `F ⊕ E`
tile, `|F|` dividing `p^a`, and `d ∣ n`. If two onsets of `F` whose residues modulo `p^a` differ
by a multiple of `p^(a-1)` are not congruent modulo `d`, then `Φ_{p^a d}` divides the mask of `E`. (Otherwise
`Φ_{p^a d}` divides every dilate `F(X^r)`, `r ≡ 1 (mod p^a)`, by Tijdeman; the roots-of-unity and
coset steps then make the two onsets congruent modulo `d`.) -/
theorem cyclotomic_dvd_right_of_not_mod_eq (hp : p.Prime) {a n : ℕ} (ha : 1 ≤ a) (hpn : ¬ p ∣ n)
    [NeZero N] (hN : N = p ^ a * n) {F E : Finset (ZMod N)} (h : IsTiling F E)
    (hcard : F.card ∣ p ^ a) {d : ℕ} (hdn : d ∣ n) (c : ℕ) {f g : ZMod N} (hf : f ∈ F)
    (hg : g ∈ F) (hfg : g.val % p ^ a = (f.val + c * p ^ (a - 1)) % p ^ a)
    (hne : g.val % d ≠ f.val % d) :
    cyclotomic (p ^ a * d) ℤ ∣ setMaskPoly E := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd ((zero_dvd_iff.mp hdn) ▸ dvd_zero p) hpn
    · exact hd
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  have hcop : Nat.Coprime (p ^ a) d := Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h' => hpn (h'.trans hdn))
  have hD : p ^ a * d ∣ N := hN ▸ mul_dvd_mul_left _ hdn
  have hD1 : p ^ a * d ≠ 1 := fun h' =>
    (Nat.one_lt_pow (by omega) hp.one_lt).ne' (Nat.eq_one_of_mul_eq_one_right h')
  by_contra hE
  have hall : ∀ r : ℕ, r % p ^ a = 1 % p ^ a →
      cyclotomic (p ^ a * d) ℤ ∣ (setMaskPoly F).comp (X ^ r) := by
    intro r hr
    have hrc : Nat.Coprime (p ^ a) r := by
      unfold Nat.Coprime
      rw [Nat.gcd_rec, hr, ← Nat.gcd_rec, Nat.gcd_one_right]
    by_contra hnot
    exact hE (cyclotomic_dvd_right_of_not_dvd_comp h
      (Nat.Coprime.coprime_dvd_right hcard hrc.symm) hD hD1 hnot)
  have hz := cyclotomic_dvd_setMaskPoly_filter_of_forall_comp hpa hd hcop hall
  exact hne (mod_eq_of_cyclotomic_dvd_filter hp ha (injOn_mod_prime_pow hp hpn hN h hcard) hz
    c hf hg hfg)

/-- On `N = p^a n` pulses (`p ∤ n`), if `|F|` divides `p^a` and `Φ_{p^i}` (`i ≤ a`) does not
divide the mask of `F`, then `Φ_{p^i e}` divides the mask of `E` for every `e ∣ n` with
`p^i e ≠ 1` (dilation by `n`). -/
theorem cyclotomic_mul_dvd_right_of_not_cyclotomic_dvd (hp : p.Prime) {a n i : ℕ}
    (hia : i ≤ a) (hpn : ¬ p ∣ n) [NeZero N] (hN : N = p ^ a * n) {F E : Finset (ZMod N)}
    (h : IsTiling F E) (hcard : F.card ∣ p ^ a) (hnot : ¬ cyclotomic (p ^ i) ℤ ∣ setMaskPoly F)
    {e : ℕ} (he : e ∣ n) (hD1 : p ^ i * e ≠ 1) : cyclotomic (p ^ i * e) ℤ ∣ setMaskPoly E := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 => hpn (h0 ▸ dvd_zero p)
  have hcop : Nat.Coprime n F.card := Nat.Coprime.coprime_dvd_right hcard
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm)
  have hsn : Nat.Coprime (p ^ i) n := Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn)
  have hD : p ^ i * e ∣ N := hN ▸ mul_dvd_mul (pow_dvd_pow p hia) he
  exact cyclotomic_dvd_right_of_not_dvd_comp h hcop hD hD1 fun hdvd => hnot
    ((cyclotomic_mul_dvd_comp_X_pow_iff_of_coprime n hn hsn he _).mp hdvd)

/-! ### The second half: a mixed difference and a count modulo `p` -/

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_val [NeZero N] (b : ℕ) :
    (X ^ N - 1 : ℤ[X]) ∣ X ^ b - X ^ ((b : ZMod N).val) := by
  rw [ZMod.val_natCast]
  have hdiv : (X : ℤ[X]) ^ b = X ^ (b % N) * X ^ (N * (b / N)) := by
    rw [← pow_add, Nat.mod_add_div]
  rw [hdiv, show (X : ℤ[X]) ^ (b % N) * X ^ (N * (b / N)) - X ^ (b % N) =
    X ^ (b % N) * (X ^ (N * (b / N)) - 1) by ring]
  exact dvd_mul_of_dvd_right (pow_one_sub_dvd_pow_mul_sub_one X N (b / N)) _

private lemma prod_cyclotomic_dvd_of_forall_dvd' {S : Finset ℕ} {P : ℤ[X]}
    (hdvd : ∀ s ∈ S, cyclotomic s ℤ ∣ P) : (∏ s ∈ S, cyclotomic s ℤ) ∣ P := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : cyclotomic a ℤ ∣ P := hdvd a (Finset.mem_insert_self a S)
    have hS_dvd : (∏ s ∈ S, cyclotomic s ℤ) ∣ P :=
      ih fun s hs ↦ hdvd s (Finset.mem_insert_of_mem hs)
    have hprim : ((cyclotomic a ℤ) * ∏ s ∈ S, cyclotomic s ℤ).IsPrimitive :=
      (cyclotomic.monic a ℤ |>.mul
        (monic_prod_of_monic _ _ fun s _ ↦ cyclotomic.monic s ℤ)).isPrimitive
    refine (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr ?_
    rw [Polynomial.map_mul]
    refine IsCoprime.mul_dvd ?_ (map_dvd (Int.castRingHom ℚ) ha_dvd)
      (map_dvd (Int.castRingHom ℚ) hS_dvd)
    rw [Polynomial.map_prod]
    refine IsCoprime.prod_right fun s hs ↦ ?_
    have hne : a ≠ s := fun h ↦ ha (h ▸ hs)
    simpa [Polynomial.map_cyclotomic] using Polynomial.cyclotomic.isCoprime_rat hne

/-- `X^N − 1` divides a polynomial that every `Φ_D` (`D ∣ N`) divides. -/
theorem X_pow_sub_one_dvd_of_forall_cyclotomic_dvd [NeZero N] {P : ℤ[X]}
    (h : ∀ D, D ∣ N → cyclotomic D ℤ ∣ P) : (X ^ N - 1 : ℤ[X]) ∣ P := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℤ]
  exact prod_cyclotomic_dvd_of_forall_dvd' fun D hD ↦ h D (Nat.dvd_of_mem_divisors hD)

/-- **A vanishing mixed difference.** If every `Φ_D` (`D ∣ N`) with `D ∤ h` and `D ∤ k` divides the
mask of `E`, then `1_E(x) + 1_E(x − h − k) = 1_E(x − h) + 1_E(x − k)` for every pulse `x`. -/
theorem setWeight_add_setWeight_sub_sub [NeZero N] {E : Finset (ZMod N)} {h k : ℕ}
    (H : ∀ D, D ∣ N → D ∣ h ∨ D ∣ k ∨ cyclotomic D ℤ ∣ setMaskPoly E) (x : ZMod N) :
    setWeight E x + setWeight E (x - h - k) = setWeight E (x - h) + setWeight E (x - k) := by
  have hw : setWeight E + setWeight (((h + k : ℕ) : ZMod N) +ᵥ E) =
      setWeight ((h : ZMod N) +ᵥ E) + setWeight ((k : ZMod N) +ᵥ E) := by
    rw [← X_pow_sub_one_dvd_maskPoly_sub_iff, maskPoly_add, maskPoly_add,
      ← setMaskPoly_eq_maskPoly, ← setMaskPoly_eq_maskPoly, ← setMaskPoly_eq_maskPoly,
      ← setMaskPoly_eq_maskPoly]
    set P := setMaskPoly E
    have key : (X ^ N - 1 : ℤ[X]) ∣ (X ^ h - 1) * (X ^ k - 1) * P :=
      X_pow_sub_one_dvd_of_forall_cyclotomic_dvd fun D hD ↦ by
        rcases H D hD with h1 | h1 | h1
        · obtain ⟨c, rfl⟩ := h1
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((cyclotomic.dvd_X_pow_sub_one D ℤ).trans
            (pow_one_sub_dvd_pow_mul_sub_one X D c)) _) _
        · obtain ⟨c, rfl⟩ := h1
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((cyclotomic.dvd_X_pow_sub_one D ℤ).trans
            (pow_one_sub_dvd_pow_mul_sub_one X D c)) _) _
        · exact dvd_mul_of_dvd_right h1 _
    obtain ⟨q0, h0⟩ := key
    obtain ⟨q1, h1⟩ := X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd ((h : ℕ) : ZMod N) E
    obtain ⟨q2, h2⟩ := X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd ((k : ℕ) : ZMod N) E
    obtain ⟨q3, h3⟩ := X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd ((h + k : ℕ) : ZMod N) E
    obtain ⟨q4, h4⟩ := X_pow_sub_one_dvd_X_pow_sub_X_pow_val (N := N) h
    obtain ⟨q5, h5⟩ := X_pow_sub_one_dvd_X_pow_sub_X_pow_val (N := N) k
    obtain ⟨q6, h6⟩ := X_pow_sub_one_dvd_X_pow_sub_X_pow_val (N := N) (h + k)
    exact ⟨q0 - q3 + q1 + q2 - q6 * P + q4 * P + q5 * P, by
      rw [pow_add] at h6
      linear_combination h0 - h3 + h1 + h2 - P * h6 + P * h4 + P * h5⟩
  have := congrFun hw x
  simp only [Pi.add_apply, setWeight_vadd, translateWeight_apply] at this
  rw [Nat.cast_add, sub_sub] at *
  exact this

/-- **The count modulo `p`.** Let `F ⊕ E` tile, `h ≠ 0` with `p h = 0`, and `k` of order prime to
`p`. Let `σ` move each onset `f` of `F` to an onset `f + h + j k` of `F`, with `σ^p = id` on `F`,
and let the mixed difference of `E` along `h` and the multiples of `k` vanish. Then `E` repeats
after `k`. (If `e₀ ∈ E` and `e₀ + k ∉ E`, the pairs `(f, e)` with `f + e` in the coset
`f₀ + e₀ + ⟨k⟩` all have `e + ⟨k⟩ ⊄ E`, hence `e − h ∈ E`; `(f, e) ↦ (σ f, e − h)` then permutes them with order
`p` and no fixed point, so `p` divides their number, the order of `k`.) -/
theorem vadd_eq_self_of_mixed (hp : p.Prime) [NeZero N] {F E : Finset (ZMod N)}
    (hT : IsTiling F E) {h k : ZMod N} (hh : h ≠ 0) (hph : p • h = 0)
    (hpk : ¬ p ∣ addOrderOf k) (σ : ZMod N → ZMod N) (hσF : ∀ f ∈ F, σ f ∈ F)
    (hσ : ∀ f ∈ F, ∃ j : ℕ, σ f = f + h + j • k) (hσp : ∀ f ∈ F, σ^[p] f = f)
    (mix : ∀ (x : ZMod N) (j : ℕ), setWeight E x + setWeight E (x + h + j • k) =
      setWeight E (x + h) + setWeight E (x + j • k)) :
    k +ᵥ E = E := by
  classical
  set m := addOrderOf k with hm_def
  have hm : 0 < m := addOrderOf_pos k
  have hmk : m • k = 0 := addOrderOf_nsmul_eq_zero k
  suffices key : ∀ e ∈ E, e + k ∈ E by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [Finset.card_vadd_finset])
    obtain ⟨e, he, rfl⟩ := Finset.mem_vadd_finset.mp hx
    rw [vadd_eq_add, add_comm]
    exact key e he
  by_contra hcon
  push Not at hcon
  obtain ⟨e₀, he₀, he₀k⟩ := hcon
  obtain ⟨f₀, hf₀⟩ := hT.nonempty_left
  have huniq := isTiling_iff_existsUnique.mp hT
  set c := f₀ + e₀ with hc
  set C := (Finset.range m).image fun j : ℕ ↦ c + j • k with hC
  set T := (F ×ˢ E).filter fun q ↦ q.1 + q.2 ∈ C with hT_def
  have hCcard : C.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact nsmul_injOn_Iio_addOrderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (add_left_cancel hij)
  have hTcard : T.card = m := by
    rw [← hCcard]
    refine Finset.card_bij (fun q _ ↦ q.1 + q.2) (fun q hq ↦ (Finset.mem_filter.mp hq).2) ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ hq
      exact (huniq (q₁.1 + q₁.2)).unique ⟨(Finset.mem_filter.mp hq₁).1, rfl⟩
        ⟨(Finset.mem_filter.mp hq₂).1, hq.symm⟩
    · intro x hx
      obtain ⟨q, ⟨hq, rfl⟩, -⟩ := huniq x
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hx⟩, rfl⟩
  have hmem : ∀ {q : ZMod N × ZMod N}, q ∈ T ↔
      q.1 ∈ F ∧ q.2 ∈ E ∧ ∃ j < m, q.1 + q.2 = c + j • k := by
    intro q
    simp only [hT_def, hC, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, hj, hq⟩
      exact ⟨h1, h2, j, hj, hq.symm⟩
    · rintro ⟨h1, h2, j, hj, hq⟩
      exact ⟨⟨h1, h2⟩, j, hj, hq.symm⟩
  -- every pair of `T` has an entry `e` with `e + ⟨k⟩ ⊄ E`
  have hbad : ∀ q ∈ T, ∃ j : ℕ, q.2 + j • k ∉ E := by
    intro q hq
    by_contra hall
    push Not at hall
    obtain ⟨hqF, hqE, j, hj, hqc⟩ := hmem.mp hq
    have hsum : q.1 + (q.2 + (m - j) • k) = c := by
      rw [← add_assoc, hqc, add_assoc, ← add_nsmul, Nat.add_sub_cancel' hj.le, hmk, add_zero]
    have he : q.2 + (m - j) • k = e₀ :=
      congrArg Prod.snd ((huniq c).unique (y₁ := (q.1, q.2 + (m - j) • k)) (y₂ := (f₀, e₀))
        ⟨Finset.mem_product.mpr ⟨hqF, hall _⟩, hsum⟩
        ⟨Finset.mem_product.mpr ⟨hf₀, he₀⟩, rfl⟩)
    apply he₀k
    rw [← he, add_assoc, ← succ_nsmul]
    exact hall _
  -- so `e − h ∈ E`
  have hH : ∀ q ∈ T, q.2 - h ∈ E := by
    intro q hq
    obtain ⟨j, hj⟩ := hbad q hq
    have hqE := (hmem.mp hq).2.1
    have := mix (q.2 - h) j
    rw [sub_add_cancel] at this
    simp only [setWeight_apply] at this
    rw [ite_eq_left hqE, ite_eq_right hj] at this
    by_contra hn
    rw [ite_eq_right hn] at this
    split_ifs at this <;> omega
  -- the permutation `(f, e) ↦ (σ f, e − h)` of `T`
  have hτ : ∀ q ∈ T, (σ q.1, q.2 - h) ∈ T := by
    intro q hq
    obtain ⟨hqF, hqE, i, hi, hqc⟩ := hmem.mp hq
    obtain ⟨j, hj⟩ := hσ q.1 hqF
    refine hmem.mpr ⟨hσF _ hqF, hH q hq, (i + j) % m, Nat.mod_lt _ hm, ?_⟩
    rw [mod_addOrderOf_nsmul, add_nsmul, hj]
    calc q.1 + h + j • k + (q.2 - h) = (q.1 + q.2) + j • k := by abel
      _ = _ := by rw [hqc, add_assoc]
  let τ : T → T := fun q ↦ ⟨(σ q.1.1, q.1.2 - h), hτ q.1 q.2⟩
  have hτi : ∀ (i : ℕ) (q : T), (τ^[i] q).1 = (σ^[i] q.1.1, q.1.2 - i • h) := by
    intro i
    induction i with
    | zero => intro q; simp
    | succ i ih =>
      intro q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [τ, ih q, succ_nsmul, sub_add_eq_sub_sub]
  have hτp : τ^[p ^ 1] = id := by
    funext q
    apply Subtype.ext
    rw [pow_one, hτi, hph, sub_zero, hσp _ (hmem.mp q.2).1]
    rfl
  have : Fact p.Prime := ⟨hp⟩
  have hfix := Equiv.Perm.card_fixedPoints_modEq (f := τ) hτp
  have hempty : Fintype.card (Function.fixedPoints τ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨q, hq⟩ ↦ hh ?_⟩
    have := congrArg (fun r : T ↦ r.1.2) hq
    simp only [τ] at this
    exact (sub_eq_self.mp this)
  rw [hempty, Fintype.card_coe, hTcard] at hfix
  exact hpk (Nat.modEq_zero_iff_dvd.mp hfix)

private lemma exists_eq_prime_pow_mul_of_not_dvd (hp : p.Prime) {a n D : ℕ} (ha : 1 ≤ a)
    (hpn : ¬ p ∣ n) (hD : D ∣ p ^ a * n) (h1 : ¬ D ∣ p ^ (a - 1) * n) :
    ∃ d, d ∣ n ∧ D = p ^ a * d := by
  have hcop : Nat.Coprime (p ^ a) n := Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn)
  have hDg : D = Nat.gcd D (p ^ a) * Nat.gcd D n := by
    rw [← Nat.Coprime.gcd_mul D hcop, Nat.gcd_eq_left hD]
  obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right D (p ^ a))
  refine ⟨Nat.gcd D n, Nat.gcd_dvd_right _ _, ?_⟩
  rcases Nat.lt_or_ge i a with hia | hia
  · exfalso
    apply h1
    rw [hDg, hgi]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) (Nat.gcd_dvd_right _ _)
  · exact hDg.trans (by rw [hgi, show i = a by omega])

/-- **Sands' Thm 2 on any cycle** (A. D. Sands, Acta Math. Acad. Sci. Hungar. 8 (1957), Thm 2
p. 69). On `N = p^a n` pulses (`p` prime, `a ≥ 1`, `p ∤ n`), if `F ⊕ E` tiles and the number of
onsets of `F` divides `p^a`, one of the two voices is periodic.

Our proof, after Sands' first steps: if `Φ_{p^a} ∤ F`, `E` repeats after `N/p`. Otherwise the
residues of `F` modulo `p^a` are distinct and form cosets of the subgroup of order `p`; let `u` be
the gcd of `n` and of the differences between onsets of `F` whose residues differ by `n p^(a-1)`.
If `u = n`, `F` repeats after `N/p`. If not, `Φ_{p^a d} ∣ E` for `d ∣ n`, `d ∤ u`, so the mixed
difference of `E` along `N/p` and `p^a u` vanishes, and the count modulo `p` of
`vadd_eq_self_of_mixed` makes `E` repeat after `p^a u`. This replaces Sands' Lemma 2 (p. 68)
and his count (pp. 72–73). -/
theorem isPeriodic_or_isPeriodic_of_card_dvd_prime_pow (hp : p.Prime) {a n : ℕ} (ha : 1 ≤ a)
    (hpn : ¬ p ∣ n) [NeZero N] (hN : N = p ^ a * n) {F E : Finset (ZMod N)} (h : IsTiling F E)
    (hcard : F.card ∣ p ^ a) : IsPeriodic F ∨ IsPeriodic E := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hpn (h0 ▸ dvd_zero p)
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  set hn := p ^ (a - 1) * n with hhn
  have hpow : p * p ^ (a - 1) = p ^ a := by rw [← pow_succ']; congr 1; omega
  have hhnpos : 0 < hn := Nat.mul_pos (pow_pos hp.pos _) hn0
  have hhnN : hn < N := by
    rw [hN, hhn]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) hn0
  have hh0 : (hn : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd hhnpos hd) (by omega)
  by_cases hΦ : cyclotomic (p ^ a) ℤ ∣ setMaskPoly F
  swap
  · exact Or.inr ⟨_, hh0, vadd_eq_self_right_of_not_cyclotomic_dvd_of_coprime hp ha hpn hN h
      hcard hΦ⟩
  have hinj := injOn_mod_prime_pow hp hpn hN h hcard
  -- `u`: the gcd of `n` and of the differences along the shift `n p^(a-1)`
  set P := (F ×ˢ F).filter (fun q : ZMod N × ZMod N =>
    q.2.val % p ^ a = (q.1.val + n * p ^ (a - 1)) % p ^ a) with hP
  set u := Nat.gcd n (P.gcd fun q => ((q.2.val : ℤ) - q.1.val).natAbs) with hu
  have hgood : ∀ d, d ∣ n → (d ∣ u ↔ ∀ f ∈ F, ∀ g ∈ F,
      g.val % p ^ a = (f.val + n * p ^ (a - 1)) % p ^ a → g.val % d = f.val % d) := by
    intro d hd
    rw [hu, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
    constructor
    · rintro ⟨-, hall⟩ f hf g hg hfg
      have := hall (f, g) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg⟩, hfg⟩)
      exact (Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr this)).symm
    · intro hall
      refine ⟨hd, fun q hq => ?_⟩
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hf, hg⟩ := Finset.mem_product.mp hq1
      exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (hall _ hf _ hg hq2).symm)
  have hun : u ∣ n := Nat.gcd_dvd_left _ _
  have hu0 : 0 < u := Nat.gcd_pos_of_pos_left _ hn0
  have hU := (hgood u hun).mp dvd_rfl
  have hcopu : Nat.Coprime (p ^ a) u := Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h' => hpn (h'.trans hun))
  -- `σ`: the onset of `F` whose residue is `n p^(a-1)` further on
  have hex : ∀ f ∈ F, ∃ g ∈ F, g.val % p ^ a = (f.val + n * p ^ (a - 1)) % p ^ a :=
    fun f hf => exists_mem_mod_eq_add hp ha hinj hΦ n hf
  let σ : ZMod N → ZMod N := fun f => if hf : f ∈ F then (hex f hf).choose else f
  have hσ : ∀ f ∈ F, σ f ∈ F ∧ (σ f).val % p ^ a = (f.val + n * p ^ (a - 1)) % p ^ a := by
    intro f hf
    simp only [σ, hf, ↓reduceDIte]
    exact (hex f hf).choose_spec
  have hσM : ∀ f ∈ F, (σ f).val ≡ f.val + hn [MOD p ^ a * u] := by
    intro f hf
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcopu).mp ⟨?_, ?_⟩
    · show _ % _ = _ % _
      rw [(hσ f hf).2, hhn, mul_comm]
    · refine Nat.ModEq.trans (hU f hf _ (hσ f hf).1 (hσ f hf).2) ?_
      rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact Dvd.dvd.mul_left hun _
  by_cases hun' : u = n
  · -- `F` repeats after `N/p`
    left
    refine ⟨_, hh0, ?_⟩
    have hsub : (hn : ZMod N) +ᵥ F ⊆ F := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_vadd_finset.mp hx
      have hM := hσM f hf
      rw [hun', ← hN, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add,
        ZMod.natCast_zmod_val] at hM
      rw [vadd_eq_add, add_comm, ← hM]
      exact (hσ f hf).1
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_vadd_finset])
  -- `E` repeats after `p^a u`
  right
  have hult : u < n := lt_of_le_of_ne (Nat.le_of_dvd hn0 hun) hun'
  obtain ⟨m', hm'⟩ := hun
  have hMN : p ^ a * u ∣ N := ⟨m', by rw [hN, hm', mul_assoc]⟩
  set k : ZMod N := ((p ^ a * u : ℕ) : ZMod N) with hk
  have hk0 : k ≠ 0 := by
    rw [hk, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (Nat.mul_pos hpa hu0) hd
    rw [hN] at this
    exact absurd (Nat.le_of_mul_le_mul_left this hpa) (by omega)
  refine ⟨k, hk0, vadd_eq_self_of_mixed hp h hh0 ?_ ?_ σ (fun f hf => (hσ f hf).1) ?_ ?_ ?_⟩
  · -- `p (N/p) = 0`
    rw [nsmul_eq_mul, ← Nat.cast_mul, hhn, ← mul_assoc, hpow, ← hN, ZMod.natCast_self]
  · -- the order of `k` is `n/u`, prime to `p`
    rw [hk, ZMod.addOrderOf_coe _ (NeZero.ne N), Nat.gcd_eq_right hMN]
    rw [show N = p ^ a * u * m' by rw [hN, hm', mul_assoc],
      Nat.mul_div_cancel_left _ (Nat.mul_pos hpa hu0)]
    exact fun hd => hpn (hd.trans ⟨u, by rw [hm', mul_comm]⟩)
  · -- `σ f = f + N/p + j k`
    intro f hf
    set x := σ f - (f + hn) with hx
    have hxv : ((x.val : ℕ) : ZMod (p ^ a * u)) = 0 := by
      have hcast : ∀ y : ZMod N, ZMod.castHom hMN (ZMod (p ^ a * u)) y = ((y.val : ℕ) : _) :=
        fun y => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [← hcast, hx, map_sub, map_add, hcast, hcast, hcast, ZMod.val_natCast,
        Nat.mod_eq_of_lt hhnN, sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
      exact hσM f hf
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hxv
    refine ⟨j, ?_⟩
    have hxk : x = j • k := by
      rw [← ZMod.natCast_zmod_val x, hj, hk, nsmul_eq_mul, Nat.cast_mul, mul_comm]
    rw [← hxk, hx]
    abel
  · -- `σ^p = id` on `F`
    intro f hf
    have hit : ∀ i, σ^[i] f ∈ F ∧ (σ^[i] f).val ≡ f.val + i * (n * p ^ (a - 1)) [MOD p ^ a] := by
      intro i
      induction i with
      | zero => exact ⟨hf, by simp [Nat.ModEq]⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨(hσ _ ih.1).1, ?_⟩
        have h1 : (σ (σ^[i] f)).val ≡ (σ^[i] f).val + n * p ^ (a - 1) [MOD p ^ a] :=
          (hσ _ ih.1).2
        refine h1.trans ((ih.2.add_right _).trans ?_)
        rw [add_mul, one_mul, add_assoc]
    obtain ⟨hpF, hpm⟩ := hit p
    apply hinj hpF hf
    simp only
    refine hpm.trans ?_
    show (f.val + p * (n * p ^ (a - 1))) % p ^ a = f.val % p ^ a
    rw [show p * (n * p ^ (a - 1)) = p ^ a * n by rw [← hpow]; ring, Nat.add_mul_mod_self_left]
  · -- the mixed difference
    intro x j
    have H : ∀ D, D ∣ N → D ∣ hn ∨ D ∣ j * (p ^ a * u) ∨
        cyclotomic D ℤ ∣ setMaskPoly E := by
      intro D hD
      by_cases h1 : D ∣ hn
      · exact Or.inl h1
      right
      rw [hN] at hD
      obtain ⟨d, hdn, rfl⟩ := exists_eq_prime_pow_mul_of_not_dvd hp ha hpn hD h1
      by_cases h2 : d ∣ u
      · exact Or.inl (Dvd.dvd.mul_left (mul_dvd_mul_left _ h2) j)
      right
      have hng := mt (hgood d hdn).mpr h2
      push Not at hng
      obtain ⟨f, hf, g, hg, hfg, hne⟩ := hng
      exact cyclotomic_dvd_right_of_not_mod_eq hp ha hpn hN h hcard hdn n hf hg hfg hne
    have := setWeight_add_setWeight_sub_sub H (x + hn + j • k)
    have hjk : ((j * (p ^ a * u) : ℕ) : ZMod N) = j • k := by
      rw [Nat.cast_mul, nsmul_eq_mul]
    rw [hjk, show x + hn + j • k - hn - j • k = x by abel,
      show x + hn + j • k - hn = x + j • k by abel,
      show x + hn + j • k - j • k = x + hn by abel] at this
    linarith

end TilingCanons
