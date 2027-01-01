module

public import Cui.Triple.Reflected
public import Cui.Triple.PrimePower
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The upper bound for the pure zero levels

Distinct positive cyclotomic factors of the integral mask are pairwise
relatively prime in the divisibility sense. The argument does not require
a Bézout identity in the integral polynomial ring. Evaluating at one
counts each prime-power factor with its underlying prime.
-/

@[expose] public section

namespace TriplePriority

open Polynomial Finset ZMod

variable {N : ℕ} [NeZero N] {B : Finset (ZMod N)}

/-- The frequency built from a divisor has exactly that additive order. -/
theorem order_of_step {D : ℕ} (hD : D ∣ N) :
    addOrderOf (↑(N / D) : ZMod N) = D := by
  have h (u : ℕ) : addOrderOf (↑(N / D) : ZMod N) ∣ u ↔ D ∣ u := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_comm]
    exact step_zero hD u
  exact Nat.dvd_antisymm ((h D).mpr dvd_rfl) ((h _).mp dvd_rfl)

/-- Any family of different zero orders over a single prime gives a
corresponding prime power dividing the cardinality. Exponents start at one. -/
theorem power_dvd_card_of_zero_orders {p : ℕ} (hp : p.Prime) (J : Finset ℕ)
    (hz : ∀ j ∈ J, ∃ k : ZMod N, addOrderOf k = p^(j+1) ∧ mask B k = 0) :
    p^J.card ∣ B.card := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : (∏ j ∈ J, cyclotomic (p^(j+1)) ℤ) ∣ intMask B := by
    refine Finset.prod_dvd_of_isRelPrime ?_ ?_
    · intro i _ j _ hij
      have hi := cyclotomic.irreducible (pow_pos hp.pos (i+1))
      have hj := cyclotomic.irreducible (pow_pos hp.pos (j+1))
      apply hi.isRelPrime_iff_not_dvd.mpr
      intro h
      have he := eq_of_monic_of_associated (cyclotomic.monic _ ℤ) (cyclotomic.monic _ ℤ)
        (hi.associated_of_dvd hj h)
      exact hij (Nat.succ.inj ((Nat.pow_right_inj hp.one_lt).mp (cyclotomic_injective he)))
    · intro j hj
      obtain ⟨k,hk,hm⟩ := hz j hj
      rw [← hk]
      exact cyclotomic_dvd_of_mask hm
  have he := map_dvd (evalRingHom (1 : ℤ)) hd
  rw [map_prod] at he
  simp [eval_one_cyclotomic_prime_pow, intMask] at he
  exact_mod_cast he

/-- For square-free cardinality every zero of pure p-power order is
at the same level for that prime, regardless of its primitive representative. -/
theorem unique_pure_level {p i j : ℕ} (hp : p.Prime) (hsq : Squarefree B.card)
    {u v : ZMod N} (hu : addOrderOf u = p^(i+1)) (hv : addOrderOf v = p^(j+1))
    (zu : mask B u = 0) (zv : mask B v = 0) : i = j := by
  by_contra hn
  have hd := power_dvd_card_of_zero_orders (B := B) hp {i,j} (by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact ⟨u,hu,zu⟩
    obtain rfl := mem_singleton.mp hl
    exact ⟨v,hv,zv⟩)
  rw [card_pair hn, pow_two] at hd
  exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hd

/-- Zero-based digit indices with pure zero order p^(j+1). -/
noncomputable def pureLevels (B : Finset (ZMod N)) (p : ℕ) : Finset ℕ := by
  classical
  exact (range (N.factorization p)).filter fun j => mask B (↑(N / p^(j+1))) = 0

theorem mem_pureLevels {p j : ℕ} (hp : p.Prime) :
    j ∈ pureLevels B p ↔ p^(j+1) ∣ N ∧ mask B (↑(N / p^(j+1))) = 0 := by
  classical
  rw [pureLevels, mem_filter, mem_range,
    hp.pow_dvd_iff_le_factorization (NeZero.ne N)]
  rfl

theorem pureLevels_dvd_card (B : Finset (ZMod N)) {p : ℕ} (hp : p.Prime) :
    p^(pureLevels B p).card ∣ B.card := by
  apply power_dvd_card_of_zero_orders hp
  intro j hj
  obtain ⟨hd,hz⟩ := (mem_pureLevels hp).mp hj
  exact ⟨_, order_of_step hd, hz⟩

theorem pureLevels_card_le_one {p : ℕ} (hp : p.Prime) (hsq : Squarefree B.card) :
    (pureLevels B p).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro i j hi hj
  obtain ⟨di,zi⟩ := (mem_pureLevels hp).mp hi
  obtain ⟨dj,zj⟩ := (mem_pureLevels hp).mp hj
  exact unique_pure_level hp hsq (order_of_step di) (order_of_step dj) zi zj

/-- Group the filtered digit list by its underlying prime. -/
theorem pureProduct_eq_prod (B : Finset (ZMod N)) :
    pureProduct B = ∏ p ∈ N.primeFactors, p^(pureLevels B p).card := by
  classical
  have aux (ps : List ℕ) :
      (((ps.flatMap fun p ↦ (List.range (N.factorization p)).map fun j ↦
        (p, (↑(N / p^(j+1)) : ZMod N))).filter fun d ↦ decide (mask B d.2 = 0)).map
        Prod.fst).prod = (ps.map fun p => p^(pureLevels B p).card).prod := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.filter_append, List.map_append, List.prod_append, ih,
        List.filter_map, List.map_map, List.map_cons, List.prod_cons]
      have hc : ((List.range (N.factorization p)).filter
          (fun j => decide (mask B (↑(N / p^(j+1))) = 0))).length =
          (pureLevels B p).card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
          List.toFinset_filter, List.toFinset_range]
        simp [pureLevels]
      simp [Function.comp_def, List.map_const', hc]
  rw [pureProduct, layers, aux, Finset.prod_map_toList]

/-- The T1 product divides the size, without any spectrality assumption. -/
theorem pureProduct_dvd_card (B : Finset (ZMod N)) : pureProduct B ∣ B.card := by
  rw [pureProduct_eq_prod]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne z hzp hzq
    have hc := (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr hne
    have hcop := (hc.pow_left (pureLevels B p).card).pow_right (pureLevels B q).card
    have h := Nat.dvd_gcd hzp hzq
    rw [hcop.gcd_eq_one] at h
    exact Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one h)
  · exact fun _ h => pureLevels_dvd_card B (Nat.mem_primeFactors.mp h).1

/-- In the square-free case only existence of a pure zero per prime divisor
remains in order to obtain T1. No divisibility hypothesis on N is needed. -/
theorem pureProduct_eq_of_exists (hsq : Squarefree B.card)
    (hex : ∀ p : ℕ, p.Prime → p ∣ B.card →
      ∃ j : ℕ, p^(j+1) ∣ N ∧ mask B (↑(N / p^(j+1))) = 0) :
    pureProduct B = B.card := by
  apply Nat.dvd_antisymm (pureProduct_dvd_card B)
  rw [pureProduct_eq_prod]
  have h (p) (hp : p ∈ B.card.primeFactors) :
      p ∈ N.primeFactors ∧ p ∣ p^(pureLevels B p).card := by
    obtain ⟨hp,hB,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨j,hj,hz⟩ := hex p hp hB
    have hm : j ∈ pureLevels B p := (mem_pureLevels hp).mpr ⟨hj,hz⟩
    exact ⟨Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hj, NeZero.ne _⟩,
      dvd_pow_self p (card_pos.mpr ⟨j,hm⟩).ne'⟩
  calc
    B.card = ∏ p ∈ B.card.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ ∣ ∏ p ∈ B.card.primeFactors, p^(pureLevels B p).card :=
      prod_dvd_prod_of_dvd _ _ fun p hp => (h p hp).2
    _ ∣ ∏ p ∈ N.primeFactors, p^(pureLevels B p).card :=
      prod_dvd_prod_of_subset _ _ _ fun p hp => (h p hp).1

end TriplePriority
