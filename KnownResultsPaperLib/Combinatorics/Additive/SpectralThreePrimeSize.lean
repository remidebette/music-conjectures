module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralMiddlePrime

/-!
# Spectra of size `p q r` on `p ^ a * q ^ b * r ^ c` pulses

For primes `p < q < r` and `b, c ≥ 1`, the rhythms of `p ^ a * q ^ b * r ^ c` pulses that share a
spectrum of `p q r` frequencies have a tiling complement in common
(`TilingCanons.hasCommonComplement_of_card_eq_mul_mul`). For example 30 onsets on 360, 720 or 900
pulses, and 42 onsets on 504 pulses.

**The proof** drops digits, prime by prime, until the size is a multiple of a cofactor:

1. the largest prime `r`: all its digits but one, by `hasCommonComplement_of_card_eq_mul_prime`, as
   `p q < r p`;
2. the middle prime `q`: all its digits but one, by `hasCommonComplement_of_middle_prime`;
3. on `p ^ a * (q r)` pulses the size is a multiple of `q r`.

**Source.** The Lean project `Er1c0v0/fuglede-cyclic-lean`, `compact/Fuglede/AllPowers.lean`
(`Fuglede.all_powers_common`), which proves this statement; the proof follows it.
-/

@[expose] public section

namespace TilingCanons

/-- **`p q r` frequencies on `p ^ a * q ^ b * r ^ c` pulses have a common complement**, for primes
`p < q < r`. -/
theorem hasCommonComplement_of_card_eq_mul_mul {n p q r a b c : ℕ} [NeZero n]
    (hn : n = p ^ a * q ^ b * r ^ c) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (hb : b ≠ 0) (hc : c ≠ 0) {Λ : Finset (ZMod n)} (hΛ : Λ.card = p * q * r) :
    HasCommonComplement Λ := by
  have hrp : r.Coprime p := (Nat.coprime_primes hr hp).2 (hpq.trans hqr).ne'
  have hrq : r.Coprime q := (Nat.coprime_primes hr hq).2 hqr.ne'
  have hp2 := hp.two_le
  refine hasCommonComplement_of_card_eq_mul_prime (p := r) (a := c) (b := p ^ a * q ^ b)
    (c := p * q) (by rw [hn, mul_comm]) hr (by lia) hc
    ((hrp.pow_right a).mul_right (hrq.pow_right b))
    ((hr.coprime_iff_not_dvd).1 (hrp.mul_right hrq)) (fun s hs hd => ?_) (fun Λ hΛ => ?_) hΛ
  · rcases hs.dvd_mul.1 hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hp).1 h
      rw [mul_comm]
      exact Nat.mul_lt_mul_of_pos_right hqr hp.pos
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hs hq).1 h
      exact Nat.mul_lt_mul_of_pos_right (hpq.trans hqr) hq.pos
  · refine hasCommonComplement_of_middle_prime (p := q) (q := p) (r := r) (a := b) (e := a)
      (by ring) hq hp hr hpq hqr hb (fun Λ hΛ => ?_) (hΛ.trans (by ring))
    exact hasCommonComplement_of_dvd_card (p := p) (a := a) (r := q * r) (by ring) hp
      (((Nat.coprime_primes hp hq).2 hpq.ne).mul_right hrp.symm) ⟨p, by rw [hΛ]; ring⟩

end TilingCanons
