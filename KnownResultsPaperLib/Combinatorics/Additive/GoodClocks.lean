module

public import KnownResultsPaperLib.Combinatorics.Additive.TilingCanons
public import PaperLib.Combinatorics.IntegerTiling.SubgroupReduction
public import PaperLib.Algebra.Polynomial.Multisection

/-!
# Pulse cycles of `p^k · q` pulses are good: no Vuza canon on 12, 24, 48 pulses

A pulse cycle is *good* (`IsGoodClock`, in
`KnownResultsPaperLib.Combinatorics.Additive.TilingCanons`; the Lean names keep the word "clock") when every rhythmic tiling canon on it repeats, in its rhythm or in its entries,
after fewer pulses than the cycle. This file proves it for a pulse cycle of `p^k · q` pulses, `p`
and `q` distinct primes (`k ≥ 0`): the second case of the classification of the good cyclic
groups, after `isGoodClock_prime_pow`.

In music: a composer working on a pulse cycle of 12, 24, 48, 96 (`2^k · 3`), 18, 54 (`3^k · 2`) or
20, 40 (`2^k · 5`) pulses can never write a Vuza canon; in every rhythmic canon there, the
rhythm or the pattern of entries is a shorter canon repeated.

## The theorem and where it comes from

* `isGoodClock_prime_pow_mul_prime`: `IsGoodClock (p ^ k * q)`.
* Literature: the cycle lengths `p^α q` are on the list of good cyclic groups in E. Amiot, *Music Through
  Fourier Space*, Springer 2016, Thm 3.30 p. 69, and Amiot, Gazette des mathématiciens 106 (2005)
  p. 11. A. D. Sands, *On the
  factorisation of finite abelian groups*, Acta Math. Acad. Sci. Hungar. 8 (1957) 65–86,
  doi:10.1007/BF02025232: p. 65 says the groups of type `(p^λ, q)` had already been
  shown good (footnote to de Bruijn, his reference [1], p. 259), and p. 73 gets them again from his
  Thm 2 (p. 69: if one factor has a prime-power number of elements, one factor is periodic),
  crediting the earlier proofs to Hajós, Rédei and de Bruijn. The same statement as Sands' Thm 2,
  with its converse, is D. T. Vuza, Perspectives of New Music 29(2) (1991), Thm 2.1 p. 33 (proof
  in part 4, 31(1) (1993), pp. 292–294).
* **The proof here is ours**, built on four results already in Lean, and its case split is the one
  of Sands' proof of Thm 2 (pp. 71–73: whether `Φ_{p^k}` and `Φ_{p^k q}` divide the mask of the
  factor with `p^μ` elements):
  - Sands for two primes (A. D. Sands, *On Keller's conjecture for certain cyclic groups*, Proc.
    Edinburgh Math. Soc. 22 (1979) 17–21, Thm 4 p. 20, from Thm 3 p. 20: one of the two factors
    does not generate the group; Coven–Meyerowitz, Lemma 2.4 p. 6, and Kolountzakis–Matolcsi,
    J. Math. Music 3 (2009), Thm 5.2 p. 11, state it in the form used here): in `A ⊕ B = ℤ/p^a q^b` with `0 ∈ A ∩ B`, one factor lies in
    `pℤ` or `qℤ`. PaperLib's `ZMod.sands_subgroup_of_two_primes`.
  - The subgroup reduction that PaperLib credits to Coven and Meyerowitz (J. Algebra 212
    (1999), Lemma 2.5 pp. 6–7 of arXiv math/9802122): if `A ⊆ pℤ/M`, the contraction of `A`
    tiles `ℤ/(M/p)` with every slice of `B`. PaperLib's
    `ZMod.IsTiling.cosetSlice_of_subset_grid`.
  - Tijdeman's dilation (Coven–Meyerowitz, Lemma 2.2 p. 6, citing R. Tijdeman 1995, Thm 1):
    `qA ⊕ B` still tiles when `q` is prime to `|A|`. PaperLib's
    `ZMod.IsTiling.dilateSetNat_left`. Here `q` divides `N`, so this general form is needed:
    the case of `q` prime to `N` (Amiot, Gazette 106 p. 10, Lemma 4; Amiot 2016 Prop 3.32 p. 69;
    Sands 1979, Thm 2 p. 20; Vuza 1991, Thm 2.3 p. 34) would not do.
  - Amiot 2016, Thm 3.28 p. 67 (`ZMod.vadd_finset_eq_self_iff_dft` in `KnownResults`) and
    PaperLib's bridge from the Fourier transform to cyclotomic factors
    (`ZMod.dft_setRealWeight_eq_zero_iff_cyclotomic_dvd`).
  PaperLib is AI-written and agent-reviewed only: the statements used were read for this file.
  The proof on paper is in `notes/known/tiling-canons.md` ("Pulse cycles of `p^k q` pulses").

## How the proof goes

Let `N = p^k q`, `k ≥ 1`, and `F ⊕ E = ℤ/N`. One of `|F|`, `|E|` is prime to `q`; call it `F`,
so `|F|` divides `p^k`. Write `Φ_d ∣ F` for "the cyclotomic polynomial `Φ_d` divides the mask
polynomial of `F`".

1. If `Φ_{p^k} ∤ F`: dilate `F` by `q` (Tijdeman); the mask of `qF` is `F(X^q)` modulo `X^N − 1`,
   so neither `Φ_{p^k}` nor `Φ_N` divides it, so both divide `E`, and `E` repeats after
   `p^(k-1) q` pulses (`vadd_eq_self_right_of_not_cyclotomic_dvd`, through Thm 3.28:
   `vadd_eq_self_of_two_cyclotomic`).
2. If `Φ_{p^k} ∣ F` and `Φ_N ∣ F`: `F` repeats after `p^(k-1) q` pulses (Thm 3.28).
3. If `Φ_{p^k} ∣ F` and `Φ_N ∤ F`: `E` repeats after `p^k` pulses (`keyStatement`, by induction on
   `k`). Translate so that `0 ∈ F ∩ E` and use Sands: `F ⊆ qℤ` would force `Φ_N ∣ F`; `E ⊆ qℤ`
   would make `q` divide `|F|`; if `F ⊆ pℤ`, its contraction meets the same hypotheses on
   `ℤ/(N/p)` against every slice of `E`, so every slice repeats after `p^(k-1)` pulses, and `E`
   after `p^k`; if `E ⊆ pℤ`, some slice `F_ν` of `F` has `Φ_{N/p} ∤ F_ν` (else `Φ_N ∣ F`) and
   `Φ_{p^(k-1)} ∣ F_ν` (`cyclotomic_dvd_setMaskPoly_cosetSlice`, by multisection), so the
   contraction of `E` repeats after `p^(k-1)` pulses (by induction, or directly when `k = 1`),
   and `E` after `p^k`.

Ours: the statements, the proof and its Lean.
-/

@[expose] public section

open scoped Pointwise
open Polynomial

namespace MusicConjectures.TilingCanons

open ZMod

variable {M : ℕ}

/-! ### Periods from cyclotomic factors (Amiot's Thm 3.28) -/

/-- The indicator of `B` with complex values, written as PaperLib writes it. -/
theorem indicator_eq_ofReal_setRealWeight' [NeZero M] (B : Finset (ZMod M)) :
    (B : Set (ZMod M)).indicator (1 : ZMod M → ℂ) = Complex.ofReal ∘ setRealWeight B := by
  funext x
  by_cases hx : x ∈ B <;> simp [setRealWeight_apply, hx]

/-- `t` is a period of `B` when, at every frequency `ξ` with `t ξ ≠ 0`, the cyclotomic polynomial
of the order of `ξ` divides the mask polynomial of `B`. -/
theorem vadd_eq_self_of_forall_cyclotomic_dvd [NeZero M] {B : Finset (ZMod M)} {t : ZMod M}
    (h : ∀ ξ : ZMod M, t * ξ ≠ 0 → cyclotomic (M / Nat.gcd ξ.val M) ℤ ∣ setMaskPoly B) :
    t +ᵥ B = B := by
  rw [vadd_finset_eq_self_iff_dft]
  intro ξ hξ
  by_contra ht
  apply hξ
  have hg : Nat.gcd ξ.val M ∣ M := Nat.gcd_dvd_right _ _
  have hgpos : 0 < Nat.gcd ξ.val M := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
  have hd : M / Nat.gcd ξ.val M ∣ M := Nat.div_dvd_of_dvd hg
  have hd0 : M / Nat.gcd ξ.val M ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hg) hgpos).ne'
  have hmem : ξ ∈ gcdStratum M (M / (M / Nat.gcd ξ.val M)) := by
    rw [Nat.div_div_self hg (NeZero.ne M), mem_gcdStratum_iff]
  rw [indicator_eq_ofReal_setRealWeight']
  exact (dft_setRealWeight_eq_zero_iff_cyclotomic_dvd hd hd0 B hmem).mpr (h ξ ht)

section TwoPrimes

variable {p q : ℕ}

theorem not_dvd_pow_of_ne (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℕ) :
    ¬ q ∣ p ^ n := fun hd =>
  hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)).symm

/-- On `p^(i+1) q` pulses, a set whose mask is divisible by `Φ_{p^(i+1)}` and by `Φ_N` repeats
after `p^i q` pulses. -/
theorem vadd_eq_self_of_two_cyclotomic (hp : p.Prime) (hq : q.Prime) (_hpq : p ≠ q) {i : ℕ}
    [NeZero M] (hM : M = p ^ (i + 1) * q) {B : Finset (ZMod M)}
    (h1 : cyclotomic (p ^ (i + 1)) ℤ ∣ setMaskPoly B) (h2 : cyclotomic M ℤ ∣ setMaskPoly B) :
    ((p ^ i * q : ℕ) : ZMod M) +ᵥ B = B := by
  apply vadd_eq_self_of_forall_cyclotomic_dvd
  intro ξ hξ
  have hpx : ¬ p ∣ ξ.val := by
    rintro ⟨c, hc⟩
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, hc, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hM]
    exact ⟨c, by ring⟩
  have hg : Nat.gcd ξ.val M ∣ p ^ (i + 1) * q := (Nat.gcd_dvd_right _ _).trans (dvd_of_eq hM)
  have hgp : Nat.Coprime (p ^ (i + 1)) (Nat.gcd ξ.val M) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      fun hd => hpx (hd.trans (Nat.gcd_dvd_left _ _)))
  have hgq : Nat.gcd ξ.val M ∣ q := hgp.symm.dvd_of_dvd_mul_left hg
  have hMq : M / q = p ^ (i + 1) := by rw [hM, Nat.mul_div_cancel _ hq.pos]
  rcases (Nat.dvd_prime hq).mp hgq with hg1 | hgq'
  · rw [hg1, Nat.div_one]
    exact h2
  · rw [hgq', hMq]
    exact h1

/-- Case 1 of the proof: if `|F|` divides `p^(i+1)` and `Φ_{p^(i+1)}` does not divide the mask of
`F`, the other voice `E` repeats after `p^i q` pulses. Through Tijdeman's dilation by `q`. -/
theorem vadd_eq_self_right_of_not_cyclotomic_dvd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {i : ℕ} [NeZero M] (hM : M = p ^ (i + 1) * q) {F E : Finset (ZMod M)} (h : IsTiling F E)
    (hcard : F.card ∣ p ^ (i + 1)) (h1 : ¬ cyclotomic (p ^ (i + 1)) ℤ ∣ setMaskPoly F) :
    ((p ^ i * q : ℕ) : ZMod M) +ᵥ E = E := by
  have hcop : Nat.Coprime q F.card := Nat.Coprime.coprime_dvd_right hcard
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)))
  have hd := h.dilateSetNat_left hcop
  have hcong := X_pow_sub_one_dvd_comp_X_pow_sub_setMaskPoly_dilateSetNat
    (h.injOn_dilateSetNat_left hcop)
  have hcycM : ∀ s, s ∣ M → cyclotomic s ℤ ∣ (X ^ M - 1 : ℤ[X]) := fun s hs => by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs, NeZero.ne M⟩)
  have htrans : ∀ s, s ∣ M → cyclotomic s ℤ ∣ setMaskPoly (dilateSetNat q F) →
      cyclotomic s ℤ ∣ (setMaskPoly F).comp (X ^ q) := fun s hs hdil => by
    have := dvd_add ((hcycM s hs).trans hcong) hdil
    rwa [sub_add_cancel] at this
  have hpkM : p ^ (i + 1) ∣ M := ⟨q, hM⟩
  have hM1 : M ≠ 1 := by
    rw [hM]
    intro h'
    nlinarith [hq.two_le, pow_pos hp.pos (i + 1)]
  have hE1 : cyclotomic (p ^ (i + 1)) ℤ ∣ setMaskPoly E := by
    refine (hd.cyclotomic_dvd_or hpkM (Nat.one_lt_pow (Nat.succ_ne_zero i) hp.one_lt).ne').resolve_left
      fun hdil => h1 ?_
    exact (cyclotomic_dvd_comp_X_pow_iff_of_not_dvd hq (not_dvd_pow_of_ne hp hq hpq _) _).mp
      (htrans _ hpkM hdil)
  have hE2 : cyclotomic M ℤ ∣ setMaskPoly E := by
    refine (hd.cyclotomic_dvd_or (dvd_refl M) hM1).resolve_left fun hdil => h1 ?_
    have h' : cyclotomic (q * p ^ (i + 1)) ℤ ∣ (setMaskPoly F).comp (X ^ q) := by
      have e : q * p ^ (i + 1) = M := by rw [hM]; ring
      rw [e]
      exact htrans M (dvd_refl M) hdil
    exact (cyclotomic_mul_dvd_comp_X_pow_iff hq
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) _).mp h'
  exact vadd_eq_self_of_two_cyclotomic hp hq hpq hM hE1 hE2

end TwoPrimes

/-! ### Contractions and slices: periods lift from `ℤ/(M/p)` to `ℤ/M` -/

section Lift

variable {p : ℕ}

theorem natCast_mul_val_add (hpM : p ∣ M) [NeZero (M / p)] (a b : ZMod (M / p)) :
    ((p * (a + b).val : ℕ) : ZMod M) = ((p * a.val : ℕ) : ZMod M) + ((p * b.val : ℕ) : ZMod M) := by
  rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add]
  have key : ∀ x m : ℕ, p * (x % m) % (p * m) = p * x % (p * m) := fun x m => by
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  have := key (a.val + b.val) (M / p)
  rwa [Nat.mul_div_cancel' hpM] at this

theorem natCast_mul_val_natCast (hpM : p ∣ M) (t : ℕ) :
    ((p * ((t : ℕ) : ZMod (M / p)).val : ℕ) : ZMod M) = ((p * t : ℕ) : ZMod M) := by
  rw [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
  have key : ∀ x m : ℕ, p * (x % m) % (p * m) = p * x % (p * m) := fun x m => by
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  have := key t (M / p)
  rwa [Nat.mul_div_cancel' hpM] at this

/-- A point of `pℤ/M` is `p` times the point of `ℤ/(M/p)` it contracts to. -/
theorem natCast_mul_val_div_of_mem_grid [NeZero M] (hpM : p ∣ M) [NeZero (M / p)] {a : ZMod M}
    (ha : a ∈ grid 0 p) : ((p * ((a.val / p : ℕ) : ZMod (M / p)).val : ℕ) : ZMod M) = a := by
  have ha_mod : a.val % p = 0 := by
    have := (mem_grid_iff_mod_eq hpM).mp ha
    rwa [ZMod.val_zero, Nat.zero_mod] at this
  have hlt : a.val / p < M / p :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hpM]; exact ZMod.val_lt a)
  rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha_mod),
    ZMod.natCast_zmod_val]

/-- Every point of `ℤ/M` is `ν + p y` with `ν < p` and `y` in `ℤ/(M/p)`. -/
theorem exists_natCast_add_mul_val [NeZero M] (hp : p.Prime) (hpM : p ∣ M) [NeZero (M / p)]
    (b : ZMod M) : ∃ ν < p, ∃ y : ZMod (M / p), ((ν + p * y.val : ℕ) : ZMod M) = b := by
  have hlt : b.val / p < M / p :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hpM]; exact ZMod.val_lt b)
  refine ⟨b.val % p, Nat.mod_lt _ hp.pos, ((b.val / p : ℕ) : ZMod (M / p)), ?_⟩
  rw [ZMod.val_natCast_of_lt hlt, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- If `A ⊆ pℤ/M` and its contraction to `ℤ/(M/p)` repeats after `t` pulses, `A` repeats after
`p t` pulses. -/
theorem vadd_eq_self_of_subgroupContract [NeZero M] (hp : p.Prime) (hpM : p ∣ M)
    {A : Finset (ZMod M)} (hA : A ⊆ grid 0 p) {t : ℕ}
    (ht : ((t : ℕ) : ZMod (M / p)) +ᵥ subgroupContract p A = subgroupContract p A) :
    ((p * t : ℕ) : ZMod M) +ᵥ A = A := by
  have : NeZero (M / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos).ne'⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hx
    have hy_eq := natCast_mul_val_div_of_mem_grid hpM (hA ha)
    have hy : ((a.val / p : ℕ) : ZMod (M / p)) ∈ subgroupContract p A := by
      rw [mem_subgroupContract_iff, hy_eq]
      exact ha
    have hty : (t : ZMod (M / p)) + ((a.val / p : ℕ) : ZMod (M / p)) ∈ subgroupContract p A := by
      rw [← ht]
      exact Finset.vadd_mem_vadd_finset hy
    have hmem := mem_subgroupContract_iff.mp hty
    rw [natCast_mul_val_add hpM, natCast_mul_val_natCast hpM, hy_eq] at hmem
    rw [vadd_eq_add]
    exact hmem
  · rw [Finset.card_vadd_finset]

/-- If every slice of `B` along `pℤ/M` repeats after `t` pulses of `ℤ/(M/p)`, `B` repeats after
`p t` pulses. -/
theorem vadd_eq_self_of_cosetSlice [NeZero M] (hp : p.Prime) (hpM : p ∣ M)
    {B : Finset (ZMod M)} {t : ℕ}
    (ht : ∀ ν < p, ((t : ℕ) : ZMod (M / p)) +ᵥ cosetSlice p ν B = cosetSlice p ν B) :
    ((p * t : ℕ) : ZMod M) +ᵥ B = B := by
  have : NeZero (M / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos).ne'⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
    obtain ⟨ν, hν, y, rfl⟩ := exists_natCast_add_mul_val hp hpM b
    have hy : y ∈ cosetSlice p ν B := mem_cosetSlice_iff.mpr hb
    have hty : (t : ZMod (M / p)) + y ∈ cosetSlice p ν B := by
      rw [← ht ν hν]
      exact Finset.vadd_mem_vadd_finset hy
    have hmem := mem_cosetSlice_iff.mp hty
    rw [Nat.cast_add, natCast_mul_val_add hpM, natCast_mul_val_natCast hpM] at hmem
    rw [vadd_eq_add, Nat.cast_add, add_left_comm]
    exact hmem
  · rw [Finset.card_vadd_finset]

/-- If `p ∣ s` and `Φ_{p s}` divides the mask of `B`, then `Φ_s` divides the mask of every slice
of `B` along `pℤ/M` (by multisection of the mask, PaperLib's `Polynomial.multisect`). -/
theorem cyclotomic_dvd_setMaskPoly_cosetSlice [NeZero M] {s : ℕ} (hp : p.Prime) (hpM : p ∣ M)
    (hps : p ∣ s) {B : Finset (ZMod M)} (h : cyclotomic (p * s) ℤ ∣ setMaskPoly B) {ν : ℕ}
    (hν : ν < p) : cyclotomic s ℤ ∣ setMaskPoly (cosetSlice p ν B) := by
  obtain ⟨G, hG⟩ := h
  rw [← cyclotomic_comp_X_pow_of_dvd hp hps ℤ] at hG
  have h1 : setMaskPoly (cosetSlice p ν B) = (setMaskPoly B).multisect p ν :=
    multisect_eq_of_eq_sum hp.pos (f := fun ν => setMaskPoly (cosetSlice p ν B))
      (setMaskPoly_eq_sum_cosetSlice hp hpM B) ν hν
  have h2 : setMaskPoly B = ∑ r ∈ Finset.range p,
      X ^ r * (cyclotomic s ℤ * G.multisect p r).comp (X ^ p) := by
    calc setMaskPoly B = (cyclotomic s ℤ).comp (X ^ p) * G := hG
      _ = (cyclotomic s ℤ).comp (X ^ p) *
            ∑ r ∈ Finset.range p, X ^ r * (G.multisect p r).comp (X ^ p) := by
          rw [sum_X_pow_mul_comp_multisect hp.pos G]
      _ = ∑ r ∈ Finset.range p, X ^ r * (cyclotomic s ℤ * G.multisect p r).comp (X ^ p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_comp]
          ring
  have h3 : cyclotomic s ℤ * G.multisect p ν = (setMaskPoly B).multisect p ν :=
    multisect_eq_of_eq_sum hp.pos (f := fun r => cyclotomic s ℤ * G.multisect p r) h2 ν hν
  rw [h1, ← h3]
  exact dvd_mul_right _ _

end Lift

/-! ### Case 3: the induction -/

section Induction

variable {p q : ℕ}

/-- The claim proved by induction on `k` (case 3 of the proof): on `p^k q` pulses, if `|F|`
divides `p^k`, `Φ_{p^k}` divides the mask of `F` and `Φ_N` does not, then `E` repeats after `p^k`
pulses. -/
def KeyStatement (p q k : ℕ) : Prop :=
  ∀ M : ℕ, M = p ^ k * q → ∀ F E : Finset (ZMod M), IsTiling F E → F.card ∣ p ^ k →
    cyclotomic (p ^ k) ℤ ∣ setMaskPoly F → ¬ cyclotomic M ℤ ∣ setMaskPoly F →
    ((p ^ k : ℕ) : ZMod M) +ᵥ E = E

theorem keyStatement_zero : KeyStatement p q 0 := by
  unfold KeyStatement
  intro M _ F E h _ h1 _
  exfalso
  rw [pow_zero, cyclotomic_one] at h1
  obtain ⟨G, hG⟩ := h1
  have h0 := congrArg (Polynomial.eval 1) hG
  rw [eval_one_setMaskPoly, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul] at h0
  have := h.nonempty_left.card_pos
  omega

/-- The step of the induction, for factors through `0`. -/
theorem keyStatement_succ_aux (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {j : ℕ}
    (ih : KeyStatement p q j) [NeZero M] (hM : M = p ^ (j + 1) * q) {F E : Finset (ZMod M)}
    (h : IsTiling F E) (hcard : F.card ∣ p ^ (j + 1))
    (h1 : cyclotomic (p ^ (j + 1)) ℤ ∣ setMaskPoly F) (hN : ¬ cyclotomic M ℤ ∣ setMaskPoly F)
    (hF0 : (0 : ZMod M) ∈ F) (hE0 : (0 : ZMod M) ∈ E) :
    ((p ^ (j + 1) : ℕ) : ZMod M) +ᵥ E = E := by
  unfold KeyStatement at ih
  have hpM : p ∣ M := ⟨p ^ j * q, by rw [hM]; ring⟩
  have hqM : q ∣ M := ⟨p ^ (j + 1), by rw [hM]; ring⟩
  have hMp : M / p = p ^ j * q := by
    rw [hM, show p ^ (j + 1) * q = p * (p ^ j * q) by ring, Nat.mul_div_cancel_left _ hp.pos]
  have hMq : M / q = p ^ (j + 1) := by rw [hM, Nat.mul_div_cancel _ hq.pos]
  have hqp := not_dvd_pow_of_ne hp hq hpq (j + 1)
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
    nlinarith [hq.two_le, pow_pos hp.pos (j + 1)]
  rcases sands_subgroup_of_two_primes hp hq (n := j + 1) (m := 1) (by rw [hM, pow_one]) h hF1'
    hE1' hF0 hE0 with hF | hF | hE | hE
  · -- `F ⊆ pℤ`: contract `F`, slice `E`
    have : NeZero (M / p) :=
      ⟨by rw [hMp]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
    have hmask := setMaskPoly_eq_comp_X_pow_subgroupContract hp hpM hF
    have hti : ∀ ν < p, IsTiling (subgroupContract p F) (cosetSlice p ν E) :=
      fun ν hν => h.cosetSlice_of_subset_grid hp hpM hF hν
    have h1' : cyclotomic (p ^ j) ℤ ∣ setMaskPoly (subgroupContract p F) :=
      (cyclotomic_mul_dvd_comp_X_pow_iff hp
        (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) _).mp
        (by rw [← hmask, ← pow_succ']; exact h1)
    have hN' : ¬ cyclotomic (M / p) ℤ ∣ setMaskPoly (subgroupContract p F) := by
      intro hd
      apply hN
      rw [hmask]
      have := cyclotomic_mul_dvd_comp_X_pow_of_dvd hp hd
      rwa [Nat.mul_div_cancel' hpM] at this
    have hcard' : (subgroupContract p F).card ∣ p ^ j := by
      rw [card_subgroupContract_of_subset_grid hp hpM hF]
      have hd : F.card ∣ p ^ j * q := by
        have := ((hti 0 hp.pos).card_mul_card).trans hMp
        rw [card_subgroupContract_of_subset_grid hp hpM hF] at this
        exact Dvd.intro _ this
      have hcop : Nat.Coprime F.card q := Nat.Coprime.coprime_dvd_left hcard
        (Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hq).mpr hpq))
      exact hcop.dvd_of_dvd_mul_right hd
    have hper : ∀ ν < p, ((p ^ j : ℕ) : ZMod (M / p)) +ᵥ cosetSlice p ν E = cosetSlice p ν E :=
      fun ν hν => ih (M / p) hMp _ _ (hti ν hν) hcard' h1' hN'
    have := vadd_eq_self_of_cosetSlice hp hpM hper
    rwa [← pow_succ'] at this
  · -- `F ⊆ qℤ`: then `Φ_N` would divide the mask of `F`
    exfalso
    apply hN
    have hmask := setMaskPoly_eq_comp_X_pow_subgroupContract hq hqM hF
    rw [hmask] at h1 ⊢
    have h1' := (cyclotomic_dvd_comp_X_pow_iff_of_not_dvd hq hqp _).mp h1
    have := cyclotomic_mul_dvd_comp_X_pow_of_dvd hq h1'
    have e : q * p ^ (j + 1) = M := by rw [hM]; ring
    rwa [e] at this
  · -- `E ⊆ pℤ`: contract `E`, slice `F`
    have : NeZero (M / p) :=
      ⟨by rw [hMp]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
    have hti : ∀ ν < p, IsTiling (subgroupContract p E) (cosetSlice p ν F) :=
      fun ν hν => h.symm.cosetSlice_of_subset_grid hp hpM hE hν
    have hMp1 : M / p ≠ 1 := by
      rw [hMp]
      intro h'
      nlinarith [hq.two_le, pow_pos hp.pos j]
    obtain ⟨ν, hν, hnot⟩ :
        ∃ ν < p, ¬ cyclotomic (M / p) ℤ ∣ setMaskPoly (cosetSlice p ν F) := by
      by_contra hall
      apply hN
      have hall' : ∀ ν < p, cyclotomic (M / p) ℤ ∣ setMaskPoly (cosetSlice p ν F) :=
        fun ν hν => by_contra fun hn => hall ⟨ν, hν, hn⟩
      have hsum : cyclotomic (p * (M / p)) ℤ ∣ setMaskPoly F := by
        rw [setMaskPoly_eq_sum_cosetSlice hp hpM F]
        exact Finset.dvd_sum fun ν hν => dvd_mul_of_dvd_right
          (cyclotomic_mul_dvd_comp_X_pow_of_dvd hp (hall' ν (Finset.mem_range.mp hν))) _
      rwa [Nat.mul_div_cancel' hpM] at hsum
    have hE' : cyclotomic (M / p) ℤ ∣ setMaskPoly (subgroupContract p E) :=
      ((hti ν hν).cyclotomic_dvd_or (dvd_refl _) hMp1).resolve_right hnot
    have hper : ((p ^ j : ℕ) : ZMod (M / p)) +ᵥ subgroupContract p E = subgroupContract p E := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · -- `k = 1`: the contraction lives on a pulse cycle of `q` pulses, a prime
        subst hj
        have hprime : (M / p).Prime := by
          rw [hMp, pow_zero, one_mul]
          exact hq
        apply vadd_eq_self_of_forall_cyclotomic_dvd
        intro ξ hξ
        have hξ0 : ξ ≠ 0 := fun h0 => hξ (by rw [h0, mul_zero])
        have hval : 0 < ξ.val := Nat.pos_of_ne_zero fun h0 => hξ0 ((ZMod.val_eq_zero ξ).mp h0)
        have hcop : Nat.Coprime (M / p) ξ.val := (Nat.Prime.coprime_iff_not_dvd hprime).mpr
          fun hd => absurd (Nat.le_of_dvd hval hd) (not_le.mpr (ZMod.val_lt ξ))
        have hg : Nat.gcd ξ.val (M / p) = 1 := hcop.symm
        rw [hg, Nat.div_one]
        exact hE'
      · -- `k ≥ 2`: induction, on the slice `F_ν`
        have h1' : cyclotomic (p * p ^ j) ℤ ∣ setMaskPoly F := by
          rw [← pow_succ']
          exact h1
        have hsl : cyclotomic (p ^ j) ℤ ∣ setMaskPoly (cosetSlice p ν F) :=
          cyclotomic_dvd_setMaskPoly_cosetSlice hp hpM (dvd_pow_self p hj.ne') h1' hν
        have hcardν : (cosetSlice p ν F).card ∣ p ^ j := by
          rw [h.symm.card_cosetSlice_of_subset_grid hp hpM hE hν]
          obtain ⟨μ, hμ, hμeq⟩ := (Nat.dvd_prime_pow hp).mp hcard
          have hμ0 : μ ≠ 0 := by
            rintro rfl
            exact hF1 (by rw [hμeq, pow_zero])
          obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + 1 := ⟨μ - 1, by omega⟩
          rw [hμeq, pow_succ, Nat.mul_div_cancel _ hp.pos]
          exact pow_dvd_pow p (by omega)
        exact ih (M / p) hMp _ _ (hti ν hν).symm hcardν hsl hnot
    have := vadd_eq_self_of_subgroupContract hp hpM hE hper
    rwa [← pow_succ'] at this
  · -- `E ⊆ qℤ`: then `q` would divide `|F|`
    exfalso
    have : NeZero (M / q) := ⟨by rw [hMq]; exact pow_ne_zero _ hp.ne_zero⟩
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

theorem keyStatement_succ (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {j : ℕ}
    (ih : KeyStatement p q j) : KeyStatement p q (j + 1) := by
  unfold KeyStatement
  intro M hM F E h hcard h1 hN
  have : NeZero M := ⟨by rw [hM]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  obtain ⟨a, ha⟩ := h.nonempty_left
  obtain ⟨b, hb⟩ := h.nonempty_right
  have hM1 : 1 < M := by
    rw [hM]
    nlinarith [hq.two_le, pow_pos hp.pos (j + 1)]
  have hpkM : p ^ (j + 1) ∣ M := ⟨q, hM⟩
  have hpk1 : 1 < p ^ (j + 1) := Nat.one_lt_pow (Nat.succ_ne_zero j) hp.one_lt
  have hF0 : (0 : ZMod M) ∈ (-a) +ᵥ F :=
    Finset.mem_vadd_finset.mpr ⟨a, ha, by rw [vadd_eq_add, neg_add_cancel]⟩
  have hE0 : (0 : ZMod M) ∈ (-b) +ᵥ E :=
    Finset.mem_vadd_finset.mpr ⟨b, hb, by rw [vadd_eq_add, neg_add_cancel]⟩
  have key := keyStatement_succ_aux hp hq hpq ih hM ((h.vadd_left (-a)).vadd_right (-b))
    (by rwa [Finset.card_vadd_finset])
    (by rwa [cyclotomic_dvd_setMaskPoly_vadd_iff _ _ hpkM hpk1])
    (by rwa [cyclotomic_dvd_setMaskPoly_vadd_iff _ _ (dvd_refl M) hM1]) hF0 hE0
  set c : ZMod M := ((p ^ (j + 1) : ℕ) : ZMod M)
  calc c +ᵥ E = c +ᵥ (b +ᵥ ((-b) +ᵥ E)) := by rw [vadd_neg_vadd]
    _ = (c + b) +ᵥ ((-b) +ᵥ E) := (add_vadd c b _).symm
    _ = (b + c) +ᵥ ((-b) +ᵥ E) := by rw [add_comm c b]
    _ = b +ᵥ (c +ᵥ ((-b) +ᵥ E)) := add_vadd b c _
    _ = E := by rw [key, vadd_neg_vadd]

theorem keyStatement (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) :
    KeyStatement p q k := by
  induction k with
  | zero => exact keyStatement_zero
  | succ j ih => exact keyStatement_succ hp hq hpq ih

end Induction

/-! ### The theorem -/

section Main

variable {p q : ℕ}

/-- On `p^(i+1) q` pulses, if the rhythm `F` has a number of onsets dividing `p^(i+1)`, the rhythm
or the entries repeat. -/
theorem isPeriodic_or_of_card_dvd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (i : ℕ)
    (hM : M = p ^ (i + 1) * q) {F E : Finset (ZMod M)} (h : IsTiling F E)
    (hcard : F.card ∣ p ^ (i + 1)) : IsPeriodic F ∨ IsPeriodic E := by
  have : NeZero M := ⟨by rw [hM]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  have hne : ∀ x : ℕ, 0 < x → x < M → ((x : ℕ) : ZMod M) ≠ 0 := fun x hx hxM h0 => by
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hx h0) (not_le.mpr hxM)
  have hlt1 : p ^ i * q < M := by
    rw [hM]
    exact mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)) hq.pos
  have hlt2 : p ^ (i + 1) < M := by
    rw [hM]
    nlinarith [hq.two_le, pow_pos hp.pos (i + 1)]
  have hc1 := hne _ (Nat.mul_pos (pow_pos hp.pos i) hq.pos) hlt1
  have hc2 := hne _ (pow_pos hp.pos (i + 1)) hlt2
  by_cases h1 : cyclotomic (p ^ (i + 1)) ℤ ∣ setMaskPoly F
  · by_cases h2 : cyclotomic M ℤ ∣ setMaskPoly F
    · exact Or.inl ⟨_, hc1, vadd_eq_self_of_two_cyclotomic hp hq hpq hM h1 h2⟩
    · exact Or.inr ⟨_, hc2, keyStatement hp hq hpq (i + 1) M hM F E h hcard h1 h2⟩
  · exact Or.inr ⟨_, hc1, vadd_eq_self_right_of_not_cyclotomic_dvd hp hq hpq hM h hcard h1⟩

/-- **Pulse cycles of `p^k · q` pulses are good** (`p ≠ q` primes, `k ≥ 0`): every rhythmic tiling
canon on them repeats, in its rhythm or in its entries, so none is a Vuza canon. The case `p^α q`
of the classification of good cyclic groups (Amiot 2016, Thm 3.30 p. 69; Sands 1957 p. 65,
Thm 2 p. 69 and p. 73; Vuza 1991, Thm 2.1 p. 33); the proof is ours (module docstring). -/
theorem isGoodClock_prime_pow_mul_prime (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) :
    IsGoodClock (p ^ k * q) := by
  rcases k with _ | i
  · rw [pow_zero, one_mul]
    have := isGoodClock_prime_pow hq one_ne_zero
    rwa [pow_one] at this
  · intro A B h
    have : NeZero (p ^ (i + 1) * q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
    have hN := h.card_mul_card
    have hqp := not_dvd_pow_of_ne hp hq hpq (i + 1)
    by_cases hqA : q ∣ A.card
    · have hqB : ¬ q ∣ B.card := by
        intro hqB
        have h2 : q * q ∣ p ^ (i + 1) * q := by
          rw [← hN]
          exact mul_dvd_mul hqA hqB
        exact hqp (Nat.dvd_of_mul_dvd_mul_right hq.pos h2)
      have hB : B.card ∣ p ^ (i + 1) :=
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqB).symm.dvd_of_dvd_mul_right
          (Dvd.intro_left _ hN)
      exact (isPeriodic_or_of_card_dvd hp hq hpq i rfl h.symm hB).symm
    · have hA : A.card ∣ p ^ (i + 1) :=
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm.dvd_of_dvd_mul_right (Dvd.intro _ hN)
      exact isPeriodic_or_of_card_dvd hp hq hpq i rfl h hA

/-- No Vuza canon on 12 pulses. -/
theorem isGoodClock_twelve : IsGoodClock 12 := by
  have h := isGoodClock_prime_pow_mul_prime Nat.prime_two Nat.prime_three (by decide) 2
  norm_num at h
  exact h

/-- No Vuza canon on 24 pulses. -/
theorem isGoodClock_twentyFour : IsGoodClock 24 := by
  have h := isGoodClock_prime_pow_mul_prime Nat.prime_two Nat.prime_three (by decide) 3
  norm_num at h
  exact h

/-- No Vuza canon on 48 pulses. -/
theorem isGoodClock_fortyEight : IsGoodClock 48 := by
  have h := isGoodClock_prime_pow_mul_prime Nat.prime_two Nat.prime_three (by decide) 4
  norm_num at h
  exact h

/-- No Vuza canon on 18 pulses (`3² · 2`). -/
theorem isGoodClock_eighteen : IsGoodClock 18 := by
  have h := isGoodClock_prime_pow_mul_prime Nat.prime_three Nat.prime_two (by decide) 2
  norm_num at h
  exact h

end Main

end MusicConjectures.TilingCanons
