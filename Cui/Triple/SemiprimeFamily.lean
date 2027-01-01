module

public import Cui.Triple.MiddleFamily

/-!
# A dichotomy for every partner of a fixed semiprime spectrum

A single partner with a low count not divisible by q prevents first-digit
compression for any partner. Complementary divisibility then forces all
low counts to attain their common lower bound r.
-/

@[expose] public section

namespace TriplePriority
open Finset

variable {N q r d M : ℕ} [NeZero N] [NeZero (q^(d-1)*M)]
    {S H : Finset (ZMod N)}

/-- One witness suffices to force uniformity across the entire family. -/
theorem semiprime_uniform_of_witness (hq : q.Prime) (hr : r.Prime)
    (hqr : q < r) (hm : H.card = q*r) (hN : N = q^d*M) (hM : ¬ q ∣ M)
    (hd : 2 ≤ d) (hH : FullFirst H q) (hc : CommonAt (q^(d-1)*M) (q*r))
    (hs : SpectralPair S H) (i : Fin q) (hi : ¬ q ∣ (prefixSet S q i.val).card) :
    ∀ U, SpectralPair U H → ∀ j : Fin q, (prefixSet U q j.val).card = r := by
  have hqH (j : Fin q) : q ∣ (prefixSet H q j.val).card := by
    have h := spectral_first_dvd hs hq hN hM hd i j
    rw [hs.1,hm] at h
    exact (hq.dvd_mul.mp ((dvd_mul_right q r).trans h)).resolve_left hi
  let _ : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨k,hk⟩ : ∃ k : Fin q, (prefixSet H q k.val).card ≤ r := by
    by_contra! h
    have hs' : (∑ _k : Fin q, r) < ∑ k : Fin q, (prefixSet H q k.val).card :=
      sum_lt_sum_of_nonempty univ_nonempty fun k _ => h k
    rw [prefix_card_total H hq.pos,hm,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul] at hs'
    exact lt_irrefl _ hs'
  have hn : ¬ r ∣ (prefixSet H q k.val).card := by
    intro h
    have he := le_antisymm hk (Nat.le_of_dvd (hH k) h)
    exact hqr.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp (he ▸ hqH k))
  intro U hu
  have hU : FullFirst U q := by
    by_contra h
    have hz := endZero_of_sparse hu hq hN hM (by omega) (.inl h)
    exact hi (endZero_forces_low_dvd hs hu hq hm (dvd_mul_right q r) hN hM
      (by omega) hz hc i)
  have hmin (j : Fin q) : r ≤ (prefixSet U q j.val).card := by
    have h := spectral_first_dvd hu hq hN hM hd j k
    rw [hu.1,hm] at h
    exact Nat.le_of_dvd (hU j) ((hr.dvd_mul.mp ((dvd_mul_left r q).trans h)).resolve_right hn)
  have hsum : (∑ _j : Fin q, r) = ∑ j : Fin q, (prefixSet U q j.val).card := by
    rw [prefix_card_total U hq.pos,hu.1,hm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact fun j => ((sum_eq_sum_iff_of_le (fun k _ => hmin k)).mp hsum j (mem_univ j)).symm

/-- The disjunction precedes the choice of partner. -/
theorem semiprime_family (hq : q.Prime) (hr : r.Prime)
    (hqr : q < r) (hm : H.card = q*r) (hN : N = q^d*M) (hM : ¬ q ∣ M)
    (hd : 2 ≤ d) (hH : FullFirst H q) (hc : CommonAt (q^(d-1)*M) (q*r)) :
    (∀ U, SpectralPair U H → ∀ i : Fin q, q ∣ (prefixSet U q i.val).card) ∨
    (∀ U, SpectralPair U H → ∀ i : Fin q, (prefixSet U q i.val).card = r) := by
  by_cases h : ∀ U, SpectralPair U H → ∀ i : Fin q, q ∣ (prefixSet U q i.val).card
  · exact .inl h
  push Not at h
  obtain ⟨S,hs,i,hi⟩ := h
  exact .inr (semiprime_uniform_of_witness hq hr hqr hm hN hM hd hH hc hs i hi)

end TriplePriority
