module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralOddSize

/-!
# Spectral sets of size `r · q^(b-1)` on `s^a · r · q^b` pulses

Let `s ≠ q` be primes, `a : ℕ`, `b ≥ 1`, and `r < q` with `s ∤ r` and `q ∤ r`.
On `n = s^a · r · q^b` pulses, every spectral set `A` of size `r · q^(b-1)` tiles
(`TilingCanons.exists_isTiling_of_card_eq_mul_prime_pow`). The case `s = 2`, `b = 2` is
`TilingCanons.exists_isTiling_of_card_eq_mul_prime_sq`.

**Proof** (no case trees, no Farkas certificates). Let `B` be a spectrum of `A`; `s` divides neither
size, so the points of `A` are different modulo `r · q^b`.
1. If `A` does not tile, then for each `t ∈ {1, …, b}` two points of `A` have the greatest common
   divisor `r · q^(b-t)` in `ℤ/(r · q^b)` (`exists_isTiling_of_gcd_ne`): so some `Φ_{s^i · q^t}`
   divides the mask of `B` (`exists_cyclotomic_dvd_of_gcd_eq`).
2. So `B` meets all the `q^b` classes modulo `q^b` (`le_card_of_cyclotomic_dvd`), and
   `q^b ≤ |B| = r · q^(b-1)`, against `r < q`.

**Sources.** For `s` odd, and for `s = 2` when `2 ^ a < q`, this is a case of Theorem B p. 1 of A. Uyar,
*Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*, preprint (not refereed),
doi:10.5281/zenodo.25109611, by another proof. No source was found for `s = 2` and `q < 2 ^ a`. The
reduction modulo `s = 2` and the packing by a missing order are Lemmas 4.2 and 4.1 of S. Gengorō,
*Fuglede's conjecture on cyclic groups of order p²q²r²*, preprint (not refereed), v3,
doi:10.5281/zenodo.25019332; here they are used for the orders `q ^ t` only.
-/

@[expose] public section

namespace TilingCanons

open ZMod

/-- **Five-parameter obstruction on `s^a · r · q^b` pulses.** If `s ≠ q` are primes, `b ≥ 1`,
`s ∤ r`, `q ∤ r` and `r < q`, then every spectral set of size `r · q^(b-1)` in `ℤ/(s^a · r · q^b)`
tiles. -/
theorem exists_isTiling_of_card_eq_mul_prime_pow {n s a r q b : ℕ} [NeZero n]
    (hs : s.Prime) (hq : q.Prime) (hsq : s ≠ q) (hb : 1 ≤ b)
    (hsr : ¬ s ∣ r) (hqr : ¬ q ∣ r) (hrq : r < q)
    (hn : n = s ^ a * r * q ^ b)
    {A B : Finset (ZMod n)} (h : ZMod.IsSpectralPair A B) (hA : A.card = r * q ^ (b - 1)) :
    ∃ C, IsTiling A C := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain rfl : n = s ^ a * (q ^ (b + 1) * r) := by rw [hn]; ring
  replace hA : A.card = q ^ b * r := hA.trans (mul_comm _ _)
  have hsq' (i : ℕ) : ¬ s ∣ q ^ i := fun hd =>
    hsq ((Nat.prime_dvd_prime_iff_eq hs hq).1 (hs.dvd_of_dvd_pow hd))
  have hsm (i : ℕ) : ¬ s ∣ q ^ i * r := fun hd => (hs.dvd_mul.1 hd).elim (hsq' i) hsr
  by_contra hno
  refine (Nat.mul_lt_mul_of_pos_left hrq (pow_pos hq.pos b)).not_ge ?_
  rw [← pow_succ, ← hA, h.card_eq]
  refine le_card_of_cyclotomic_dvd hs (hsq' _) ((dvd_mul_right _ r).trans (dvd_mul_left _ _))
    (h.card_eq ▸ hA ▸ hsm b) fun d hd => ?_
  obtain ⟨hd1, hd⟩ := Finset.mem_erase.1 hd
  obtain ⟨t, ht, rfl⟩ := (Nat.dvd_prime_pow hq).1 (Nat.dvd_of_mem_divisors hd)
  have ht0 : t ≠ 0 := fun h0 => hd1 (by rw [h0, pow_zero])
  by_contra hnone
  refine hno (exists_isTiling_of_gcd_ne hq hqr hA (fun x hx y hy => eq_of_mod_eq_of_not_dvd_card
    hs (Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (s ^ a * (q ^ (b + 1) * r))))) h
    (hA ▸ hsm b) hx hy) (j := b + 1 - t) (by lia) fun x hx y hy hxy => hnone ?_)
  exact exists_cyclotomic_dvd_of_gcd_eq hs (hsm _) h hx hy
    (by rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel ht]) hd1 hxy

/-- **Odd sizes on `2^a · r · q²` pulses.** For `r` odd and an odd prime `q > r`, every spectral set
of size `r · q` tiles. -/
theorem exists_isTiling_of_card_eq_mul_prime_sq {n a r q : ℕ} [NeZero n]
    (hq : q.Prime) (hq2 : q ≠ 2) (hr_odd : ¬ 2 ∣ r) (hqr : ¬ q ∣ r) (hrq : r < q)
    (hn : n = 2 ^ a * r * q ^ 2)
    {A B : Finset (ZMod n)} (h : ZMod.IsSpectralPair A B) (hA : A.card = r * q) :
    ∃ C, IsTiling A C :=
  exists_isTiling_of_card_eq_mul_prime_pow (b := 2) Nat.prime_two hq hq2.symm (by norm_num)
    hr_odd hqr hrq hn h (by simpa using hA)

end TilingCanons
