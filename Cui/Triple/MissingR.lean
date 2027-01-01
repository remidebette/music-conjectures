module

public import Cui.Triple.Verified
public import Cui.Triple.TileZero
public import Cui.Triple.KeepLabels
public import Cui.Triple.AbsentLargest

/-!
# Missing largest prime

With r absent the compressed counterexample at the middle prime is impossible.
The middle exponent can therefore be lowered for the whole spectral family.
The final theorem allows other prime factors and does not require p or q
to divide the original modulus.
-/

@[expose] public section

namespace TriplePriority
open Finset

variable {N p q r a b c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- A missing first p-digit on the column side permits deletion at the
opposite end of the same axis. All q-labels survive unchanged. -/
theorem no_largest_bad (h : BadMiddle A B p q r b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) (hb : 2 ≤ b)
    (hN : N = 2^c*(q^b*p^a)) : False := by
  induction a generalizing N with
  | zero =>
    exact no_largest_zero h hp hq hr hp2 hpq hqr hb (by simpa using hN : N = 2^c*q^b)
  | succ i ih =>
    by_cases hf : FullFirst B p
    · exact no_largest_full_first h hp hq hr hp2 hpq hqr (Nat.succ_pos i) hb hN hf
    let M := 2^c*q^b
    have hM : ¬ p ∣ M := hp.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hp Nat.prime_two).mpr hp2.ne').pow_right c).mul_right
        (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_right b))
    have hM0 : M ≠ 0 := fun h0 => hM (h0 ▸ dvd_zero p)
    let _ : NeZero (p^(i+1-1)*M) :=
      ⟨Nat.mul_ne_zero (pow_pos hp.pos _).ne' hM0⟩
    have he : N = p^(i+1)*M := by unfold M; rw [hN]; ac_rfl
    have hz := endZero_of_sparse h.pair.symm hp he hM (Nat.succ_pos i) (.inl hf)
    obtain ⟨X, Y, hbad⟩ := compress_bad_middle h hp he hM (Nat.succ_pos i)
      (dvd_mul_left (q^b) (2^c)) hb (.inr hz)
    exact ih hbad (by unfold M; rw [Nat.add_sub_cancel]; ac_rfl)

/-- A supported modulus can have arbitrarily many copies of p and q.
For b at most one, the middle-prime bound already applies. -/
theorem missing_largest_supported (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hqr : q < r)
    (hN : N = 2^c*(q^b*p^a)) : CommonAt N (p*q*r) := by
  induction b using Nat.strong_induction_on generalizing N with
  | ind b ih =>
    let M := 2^c * p^a
    have hM : ¬ q ∣ M := hq.coprime_iff_not_dvd.mp
      ((((Nat.coprime_primes hq Nat.prime_two).mpr (hp2.trans hpq).ne').pow_right c).mul_right
        (((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a))
    have he : N = q^b*M := hN.trans (mul_left_comm ..)
    by_cases hb : 2 ≤ b
    · have hf : N = q*(q^(b-1)*M) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ b by omega), ← he]
      let _ : NeZero (q^(b-1)*M) := ⟨fun h => NeZero.ne N (by rw [hf,h,mul_zero])⟩
      have hc : CommonAt (q^(b-1)*M) (p*q*r) :=
        ih (b-1) (by omega) (N := q^(b-1)*M) (mul_left_comm ..)
      intro B hB
      apply common_end_transfer hq hf he hM hB _ hc
      rcases odd_middle_family hp hq hr hpq hqr hB he hM hb hc with
        h | h | ⟨X, Y, h⟩
      · exact .inl h
      · exact .inr h
      · exact (no_largest_bad h hp hq hr hp2 hpq hqr hb hN).elim
    · apply triple_second hp hq hr hpq hqr
      have hsmall : q^b ∣ q := by
        simpa only [pow_one] using (Nat.pow_dvd_pow q (show b ≤ 1 by omega))
      have hdiv : N ∣ q*M := he.dvd.trans (Nat.mul_dvd_mul hsmall (dvd_refl M))
      rw [pow_two]
      exact fun hd => hM (Nat.dvd_of_mul_dvd_mul_left hq.pos (hd.trans hdiv))

/-- For every positive modulus missing the largest prime, the same
translations tile all spectral partners of a fixed spectrum. -/
theorem triple_missing_largest (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hmiss : ¬ r ∣ N) :
    CommonAt N (p*q*r) := by
  by_cases h2 : p = 2
  · exact triple_even_size_or_odd_modulus hp hq hr hpq hqr (.inl h2)
  have hp2 := lt_of_le_of_ne hp.two_le (Ne.symm h2)
  apply common_supported_divisors
  intro D inst hD hs
  obtain ⟨c,a,b,n,_,he⟩ := triple_core_factorization hp hq hr hpq hqr hs
  have hn : n = 0 := by
    by_contra h
    have hrD : r ∣ D := by rw [he]; exact dvd_mul_of_dvd_right (dvd_pow_self r h) _
    exact hmiss (hrD.trans hD)
  rw [hn, pow_zero, mul_one] at he
  exact missing_largest_supported hp hq hr hp2 hpq hqr
    (show D = 2^c*(q^b*p^a) by rw [he]; ac_rfl)

/-- Unconditional divisibility for the cardinality of the original
spectral pair. No tiling assertion in the repeated-prime case is needed. -/
theorem triple_card_dvd (hs : SpectralPair A B) (hB : B.card = p*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) : p*q*r ∣ N := by
  classical
  have hdiv (hc : CommonAt N (p*q*r)) : p*q*r ∣ N := by
    obtain ⟨T, hT⟩ := hc B hB
    have ht : Tiles (A : Set (ZMod N)) (T.toFinset : Set (ZMod N)) := by
      simpa using hT A (hs.1.trans hB) hs
    have he := tiled_card ht
    rw [hs.1, hB] at he
    exact ⟨T.toFinset.card, he.symm⟩
  by_cases hpd : p ∣ N
  swap
  · apply hdiv
    apply verified_common hp hq hr hpq hqr
    exact .inr (.inr (.inl (fun h => hpd ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h))))
  by_cases hqd : q ∣ N
  swap
  · exact hdiv (triple_second hp hq hr hpq hqr
      (fun h => hqd ((dvd_pow_self q (by decide : 2 ≠ 0)).trans h)))
  by_cases hrd : r ∣ N
  swap
  · exact hdiv (triple_missing_largest hp hq hr hpq hqr hrd)
  have h1 := (Nat.coprime_primes hp hq).mpr hpq.ne
  have h2 := ((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_left
    ((Nat.coprime_primes hq hr).mpr hqr.ne)
  exact h2.mul_dvd_of_dvd_of_dvd (h1.mul_dvd_of_dvd_of_dvd hpd hqd) hrd

end TriplePriority
