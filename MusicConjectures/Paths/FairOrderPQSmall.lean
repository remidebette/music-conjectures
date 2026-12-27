module

public import MusicConjectures.Paths.Data.TurningOrderData
public import MusicConjectures.Paths.FairOrderThreePrime
public import MusicConjectures.Paths.TurningOrderTable
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Fair traversals for every generating set of the groups of order `p q < 2000`

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "One line outside N") for the
non-abelian groups `G` of order `p q`, `q < p` odd primes. `FairOrderThreePrime.lean` settles
`q = 3`, and reduces `q ≥ 5` to turning orders of `ℤ/p`. For small orders these are in the tables
of `Data/TurningOrderData.lean`, found by a search (`scripts/fair_pq_turning.py`) and tested here
by the kernel (`TurningOrder.pairOk`).

* `hasTurningOrder_of_lt_two_thousand`: for primes `5 ≤ q < p` with `p q < 2000`, `ℤ/p` has a turning
  order for every `t ≠ 1` with `t ^ q = 1`. Such a `t` exists only when `q` divides `p - 1`, which
  leaves 35 orders, from `55 = 11 · 5` to `1967 = 281 · 7`.
* `fair_order_pq_of_lt_two_thousand`: every set that generates a non-abelian group of order
  `p q < 2000`, `q < p` odd primes, gives a Cayley graph with a nonempty list of Hamiltonian paths
  using every edge equally often.
* `fair_order_fifty_five`: the first case beyond `q = 3`, the order 55.

Ours (no source): the statements, the tables and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset TurningOrder TurningOrderData

/-- Every table passes the test. -/
theorem tables_ok : (tables.all fun a => pairOk a.1 a.2.1 a.2.2) = true := by decide +kernel

/-- `n` has a divisor `d` with `2 ≤ d < 32` other than itself, so it is not prime. -/
def hasSmallDivisor (n : ℕ) : Bool :=
  (List.range 32).any fun d => Nat.blt 1 d && Nat.blt d n && n % d == 0

theorem hasSmallDivisor_eq_false {n : ℕ} (hn : n.Prime) : hasSmallDivisor n = false := by
  rw [hasSmallDivisor, List.any_eq_false]
  intro d _ h
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases (Nat.dvd_prime hn).1 (Nat.dvd_of_mod_eq_zero h3) with rfl | rfl <;> omega

/-- The tables leave out no pair: for `5 ≤ q < p` with `p q < 2000` and `p ≡ 1` modulo `q`, one of
`p`, `q` has a small divisor or the pair `(p, q)` has a table. -/
theorem tables_complete : ((List.range 45).all fun q => Nat.blt q 5 || hasSmallDivisor q ||
    (List.range 400).all fun p => Nat.ble p q || Nat.ble 2000 (p * q) || !(p % q == 1) ||
      hasSmallDivisor p || tables.any fun a => a.1 == p && a.2.1 == q) = true := by
  decide +kernel

/-- **Turning orders for all small orders.** For primes `5 ≤ q < p` with `p q < 2000`, `ℤ/p` has a
turning order for every `t ≠ 1` with `t ^ q = 1`. -/
theorem hasTurningOrder_of_lt_two_thousand {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hq5 : 5 ≤ q) (hpq : p * q < 2000) (t : ZMod p) (ht1 : t ≠ 1) (ht : t ^ q = 1) :
    HasTurningOrder p q t := by
  have hp' : Fact p.Prime := ⟨hp⟩
  -- `t` has order `q`, so `q` divides `p - 1`
  have hdvd : q ∣ p - 1 := by
    have h0 : t ≠ 0 := by
      rintro rfl
      rw [zero_pow hq.ne_zero] at ht
      exact zero_ne_one ht
    rw [← orderOf_eq_prime ht ht1 (hp := ⟨hq⟩)]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  have hmod : p % q = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h1 : p = 1 + q * m := by have := hp.two_le; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hq45 : q < 45 := by nlinarith
  have hp400 : p < 400 := by nlinarith
  have h := tables_complete
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq,
    Nat.ble_eq, beq_eq_false_iff_ne, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨T, ha⟩ : ∃ T, (p, q, T) ∈ tables := by
    simpa [hq5.not_gt, hasSmallDivisor_eq_false hp, hasSmallDivisor_eq_false hq, hqp.not_ge,
      hpq.not_ge, hmod] using (h q hq45).resolve_left (by
        simp [hq5.not_gt, hasSmallDivisor_eq_false hq]) p hp400
  exact hasTurningOrder_of_pairOk hp.one_lt (List.all_eq_true.1 tables_ok _ ha) t ht1 ht

/-- **Fair traversals for the groups of order `p q < 2000`.** Let `G` be a non-abelian group of
order `p q < 2000`, with `q < p` primes and `q ≠ 2`, and `S` any set that generates `G`. Then
`mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same positive number
of times. -/
theorem fair_order_pq_of_lt_two_thousand {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hpq : p * q < 2000)
    (hG : Fintype.card G = p * q) (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  by_cases hq3 : q = 3
  · subst hq3
    exact fair_order_three_mul_prime hp hqp (hG.trans (mul_comm _ _)) hnc S hS
  have hq5 : 5 ≤ q := by
    have h4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
    have := hq.two_le
    omega
  exact fair_order_pq_of_turning hp hq hqp hq2 hG hnc S hS
    (hasTurningOrder_of_lt_two_thousand hp hq hqp hq5 hpq)

/-- **Fair traversals for the group of order 55.** Let `G` be a non-abelian group of order 55 and
`S` any set that generates `G`. Then `mulCayley S` has a nonempty list of Hamiltonian paths that use
every edge the same positive number of times. -/
theorem fair_order_fifty_five {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : Fintype.card G = 55) (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k :=
  fair_order_pq_of_lt_two_thousand (p := 11) (q := 5) Nat.prime_eleven Nat.prime_five (by norm_num)
    (by norm_num) (by norm_num) hG hnc S hS

end FairOrderPQ
