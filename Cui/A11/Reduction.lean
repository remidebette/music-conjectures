module

public import Cui.A11.OnePrime
public import Cui.A11.Saturated

/-! No condition on the prime support of the original ambient order. -/

@[expose] public section

namespace A11
open TriplePriority Finset
variable {N D m p q k l : ℕ} [NeZero N]

theorem factor_over (h : D ≠ 0) {S : Finset ℕ} (sub : D.primeFactors ⊆ S) :
    D = ∏ r ∈ S, r ^ D.factorization r := by
  refine (Nat.prod_primeFactors_pow_factorization h).trans (prod_subset sub ?_)
  intro r _ hr
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hr
  rw [hr,pow_zero]

/-- Prime powers include exponent zero. This also proves the one-point case. -/
theorem prime_power (hp : p.Prime) (k : ℕ) : CommonAt N (p^k) := by
  apply common_supported_divisors
  intro D inst _ hs
  have sub : D.primeFactors ⊆ ({2,p} : Finset ℕ) := by
    intro r hr
    obtain ⟨hr,hrD,_⟩ := Nat.mem_primeFactors.mp hr
    by_cases h : r = 2
    · exact mem_insert.mpr (.inl h)
    have hd := hr.dvd_of_dvd_pow (hs r hr (lt_of_le_of_ne hr.two_le (Ne.symm h)) hrD)
    exact mem_insert.mpr (.inr (mem_singleton.mpr ((hp.dvd_iff_eq hr.ne_one).mp hd).symm))
  have he := factor_over (NeZero.ne D) sub
  by_cases h : p = 2
  · rw [← h,show ({p,p} : Finset ℕ) = {p} by simp,prod_singleton] at he
    exact prime_modulus_power hp he (pow_pos hp.pos k)
  rw [prod_pair (Ne.symm h)] at he
  exact odd_axis hp (by have := hp.two_le; omega) he (hp.odd_of_ne_two h).pow

/-- Exactly the p=2 and p>2 supported shapes, with no claim that every
factor of the size occurs in the original modulus. -/
theorem supported_pair (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (core : ∀ (c a b D : ℕ) [NeZero D], (p = 2 → c = 0) →
      D = 2^c * p^a * q^b → CommonAt D (p^k*q^l)) :
    CommonAt N (p^k*q^l) := by
  apply common_supported_divisors
  intro D inst _ hs
  have sub : D.primeFactors ⊆ ({2,p,q} : Finset ℕ) := by
    intro r hr
    obtain ⟨hr,hrD,_⟩ := Nat.mem_primeFactors.mp hr
    simp only [mem_insert,mem_singleton]
    by_cases h : r = 2
    · exact .inl h
    have hr2 := hr.two_le
    rcases hr.dvd_mul.mp (hs r hr (by omega) hrD) with h | h
    · exact .inr (.inl ((hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow h)).symm)
    · exact .inr (.inr ((hq.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow h)).symm)
  have he := factor_over (NeZero.ne D) sub
  by_cases e : p = 2
  · rw [← e,insert_idem,prod_pair lt.ne] at he
    exact core 0 _ _ D (fun _ => rfl) (by rw [pow_zero,one_mul]; exact he)
  have out : 2 ∉ ({p,q} : Finset ℕ) := by
    have h := hp.two_le.trans_lt lt
    simp [Ne.symm e,h.ne]
  rw [prod_insert out,prod_pair lt.ne,← mul_assoc] at he
  exact core _ _ _ D (fun h => (e h).elim) he

/-- An even, unbounded-exponent family with no restriction on N. -/
theorem even_large_prime (hq : q.Prime) (h2q : 2 < q) (hsmall : 2^k < q) :
    CommonAt N (2^k*q) := by
  rw [show 2^k*q = 2^k*q^1 by rw [pow_one]]
  apply supported_pair Nat.prime_two hq h2q
  intro c a b D inst hzero hn
  rw [hzero rfl,pow_zero,one_mul] at hn
  rw [pow_one]
  let _ : NeZero (q*D) := ⟨Nat.mul_ne_zero hq.ne_zero (NeZero.ne D)⟩
  apply common_of_multiple (N := q*D) (k := q) rfl
  have co := (Nat.coprime_primes Nat.prime_two hq).mpr h2q.ne
  refine lower_large_axis hq hsmall (hq.coprime_iff_not_dvd.mp (co.symm.pow_right a))
    ?_ (Nat.succ_pos b) (by rw [hn,pow_succ]; ac_rfl)
  intro E inst hE
  exact saturated_power Nat.prime_two (Nat.prime_two.coprime_iff_not_dvd.mp co)
    (hE.trans (Nat.mul_comm ..))

theorem semiprime (hp : p.Prime) (hq : q.Prime) (lt : p < q) : CommonAt N (p*q) := by
  by_cases e : p = 2
  · subst p
    simpa using (even_large_prime (N := N) (k := 1) hq lt (by simpa using lt))
  exact odd_semiprime hp hq (by have := hp.two_le; omega) lt

theorem at_most_one (pos : 0 < m) (h : m.primeFactors.card ≤ 1) : CommonAt N m := by
  by_cases e : m.primeFactors.card = 0
  · have he := factor_over pos.ne' (Subset.refl m.primeFactors)
    rw [card_eq_zero.mp e,prod_empty] at he
    rw [he]
    simpa using (prime_power (N := N) Nat.prime_two 0)
  obtain ⟨p,hp⟩ := card_eq_one.mp (show m.primeFactors.card = 1 by omega)
  have pr := Nat.prime_of_mem_primeFactors (show p ∈ m.primeFactors by simp [hp])
  have he := factor_over pos.ne' (Subset.refl m.primeFactors)
  rw [hp,prod_singleton] at he
  exact he.symm ▸ prime_power pr (m.factorization p)

/-- The remaining case of the reduction, proved as A11.core in Finite.lean. -/
def Core : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  ∀ k l : ℕ, 0 < k → 0 < l → (1 < k ∨ 1 < l) →
  ∀ c a b D : ℕ, ∀ [NeZero D], (p = 2 → c = 0) →
    D = 2^c * p^a * q^b → CommonAt D (p^k*q^l)

def Goal : Prop :=
  ∀ (N : ℕ) [NeZero N] (m : ℕ), 0 < m → m.primeFactors.card ≤ 2 → CommonAt N m

theorem goal_of_core (proof : Core) : Goal := by
  intro N inst m pos h
  by_cases few : m.primeFactors.card ≤ 1
  · exact at_most_one pos few
  obtain ⟨r,s,ne,rs⟩ := card_eq_two.mp (show m.primeFactors.card = 2 by omega)
  obtain ⟨p,q,lt,hpq⟩ : ∃ p q, p < q ∧ m.primeFactors = {p,q} := by
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ⟨r,s,lt,rs⟩
    · exact ⟨s,r,lt,rs.trans (pair_comm _ _)⟩
  have pm : p ∈ m.primeFactors := by simp [hpq]
  have qm : q ∈ m.primeFactors := by simp [hpq]
  have hp := Nat.prime_of_mem_primeFactors pm
  have hq := Nat.prime_of_mem_primeFactors qm
  have he := factor_over pos.ne' (Subset.refl m.primeFactors)
  rw [hpq,prod_pair lt.ne] at he
  rw [← Nat.support_factorization,Finsupp.mem_support_iff] at pm qm
  rw [he]
  by_cases repeat' : 1 < m.factorization p ∨ 1 < m.factorization q
  · exact supported_pair hp hq lt (proof p q hp hq lt _ _ (by omega) (by omega) repeat')
  rw [show m.factorization p = 1 by omega, show m.factorization q = 1 by omega,pow_one,pow_one]
  exact semiprime hp hq lt

theorem goal_iff_core : Goal ↔ Core := by
  refine ⟨?_,goal_of_core⟩
  intro g p q hp hq _ k l hk hl _ c a b D inst _ _
  apply g D _ (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
  rw [Nat.primeFactors_mul (pow_pos hp.pos k).ne' (pow_pos hq.pos l).ne',
    Nat.primeFactors_prime_pow hk.ne' hp, Nat.primeFactors_prime_pow hl.ne' hq,
    singleton_union]
  exact card_le_two

end A11
