module

public import Cui.Triple.OneAxis
public import Cui.Triple.AllPowers

/-!
# Odd semiprime cardinality at any cyclic modulus

A repeated larger prime cannot have full first-digit support on both
sides. This gives a uniform end transfer for a fixed spectrum. A single
remaining copy is covered by the theorem for one long odd axis.
-/

@[expose] public section

namespace TriplePriority
open Finset

variable {N p q a b c M : ℕ} [NeZero N] {A B : Finset (ZMod N)}

omit [NeZero N] in
private theorem semiprime_small_class (hq : q.Prime) (hm : A.card = p*q) :
    ∃ i : Fin q, (prefixSet A q i.val).card ≤ p := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  by_contra! h
  have hlt : (∑ _i : Fin q, p) < ∑ i : Fin q, (prefixSet A q i.val).card :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, prefix_card_total A hq.pos,
    hm, mul_comm] at hlt
  exact lt_irrefl _ hlt

/-- At least one first digit is missing if the larger prime repeats. -/
theorem semiprime_missing_first (hs : SpectralPair A B)
    (hq : q.Prime) (hpq : p < q) (hm : B.card = p*q)
    (hN : N = q^b*M) (hM : ¬ q ∣ M) (hb : 2 ≤ b) :
    ¬ FullFirst A q ∨ ¬ FullFirst B q := by
  obtain ⟨i, hi⟩ := semiprime_small_class hq (hs.1.trans hm)
  obtain ⟨j, hj⟩ := semiprime_small_class hq hm
  have h := spectral_first_dvd hs hq hN hM hb i j
  rw [hs.1, hm] at h
  rcases hq.dvd_mul.mp ((dvd_mul_left q p).trans h) with h | h
  · exact .inl fun hf => (hi.trans_lt hpq).not_ge (Nat.le_of_dvd (hf i) h)
  · exact .inr fun hf => (hj.trans_lt hpq).not_ge (Nat.le_of_dvd (hf j) h)

/-- The induction is uniform over all partners of the same B at each step. -/
theorem semiprime_supported (hp : p.Prime) (hq : q.Prime) (h2 : 2 < p)
    (hpq : p < q) (hb : 0 < b) (hN : N = q^b*(2^c*p^a)) :
    CommonAt N (p*q) := by
  induction b generalizing N with
  | zero => exact (lt_irrefl 0 hb).elim
  | succ i ih =>
    by_cases hi : i = 0
    · have he : N = 2^c*(p^a*q) := by rw [hN, hi, pow_one]; ac_rfl
      have hpq' := hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr hpq.ne)
      have hodd : Odd (p^a*q) :=
        (hp.odd_of_ne_two h2.ne').pow.mul (hq.odd_of_ne_two (h2.trans hpq).ne')
      exact common_one_odd_axis hp h2 he hpq' hodd
    · let K := q^i * (2^c*p^a)
      have he : N = q*K := by rw [hN, pow_succ', mul_assoc]
      let _ : NeZero K := ⟨fun h => NeZero.ne N (by rw [he, h, mul_zero])⟩
      have hc : CommonAt K (p*q) := ih (N := K) (Nat.pos_of_ne_zero hi) rfl
      have hM : ¬ q ∣ 2^c*p^a := hq.coprime_iff_not_dvd.mp
        ((((Nat.coprime_primes hq Nat.prime_two).mpr (h2.trans hpq).ne').pow_right c).mul_right
          (((Nat.coprime_primes hq hp).mpr hpq.ne').pow_right a))
      intro B hB
      apply common_end_transfer hq he hN hM hB _ hc
      by_cases hf : FullFirst B q
      · left
        intro A hs
        have ha := (semiprime_missing_first hs hq hpq hB hN hM (by omega)).resolve_right
          (not_not.mpr hf)
        exact endZero_of_sparse hs hq hN hM hb (.inl ha)
      · exact .inr fun _ hs => endZero_of_sparse hs.symm hq hN hM hb (.inl hf)

/-- No divisibility of the modulus by the cardinality is assumed. -/
theorem odd_semiprime (hp : p.Prime) (hq : q.Prime) (h2 : 2 < p) (hpq : p < q) :
    CommonAt N (p*q) := by
  apply common_supported_divisors
  intro D inst _ hs
  have hs' : ∀ l : ℕ, l.Prime → 2 < l → l ∣ D → l ∣ 2*p*q := by
    intro l hl h2l hld
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (hs l hl h2l hld) _
  obtain ⟨u, c, a, b, hu, he⟩ :=
    triple_core_factorization Nat.prime_two hp hq h2 hpq hs'
  rw [hu rfl, pow_zero, one_mul] at he
  let _ : NeZero (q*D) := ⟨Nat.mul_ne_zero hq.ne_zero (NeZero.ne D)⟩
  apply common_of_multiple (N := q*D) (k := q) rfl
  exact semiprime_supported hp hq h2 hpq (Nat.succ_pos b)
    (show q*D = q^(b+1)*(2^c*p^a) by rw [he, pow_succ]; ac_rfl)

end TriplePriority
