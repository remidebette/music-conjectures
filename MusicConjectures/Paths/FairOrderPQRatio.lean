module

public import MusicConjectures.Paths.FairOrderPQArc

/-!
# Fair traversals from two levels whose steps are in the ratio 2 or 3

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Two levels whose steps are in a
good ratio") for the non-abelian groups `G` of order `p q`, `q < p` odd primes, when `S` has only one
element `c` of its line, up to inverse.

**Theorem** (`fair_order_pq_of_ratio`). If `S` generates `G` and has some `n` of order `p`, some `c`
of order `q`, the element `c ^ j * n ^ κ * c ^ (-j)` or its inverse, with `κ` one of `1`, `2`, `3`
and `j` not a multiple of `q`, and no other element than `1`, `c`, `c⁻¹` in the subgroup of `c`, then
`mulCayley S` has a fair traversal.

**Theorem** (`fair_order_pq_of_power`). If `c ^ j * n * c ^ (-j)` is `n ^ 2`, `n ^ 3` or the inverse
of one of them, no such element is asked of `S`: the pair `{n, c}` itself has a fair traversal. In
the affine group of `ℤ/p` this says that `2` or `3` is a power of the multiplier `r` of `c`, up to
sign.

Proof. `IsPQ.fair_of_arc` asks for an order of `N` whose steps are seen from two levels as steps of
`S`. For the ratio `κ` this is an order of `0, …, p - 1` whose steps are `± 1` and `± κ` in turn
(`exists_ratio_order`). It repeats one block:

* `κ = 1`: `0, 1`;
* `κ = 2`: `0, 1, 3, 2` when `p` is `1` modulo `4`, and `1, 0, 2, 3` when `p` is `3` modulo `4`;
* `κ = 3`: `0, 1, 4, 5, 2, 3` when `p` is `1` modulo `6`, and `2, 3, 0, 1, 4, 5` when it is `5`.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley

/-- **Good ratios.** For `κ` one of `1`, `2`, `3` and `p` prime to `6`, the numbers `0, …, p - 1`
have an order whose steps are `± 1` and `± κ` in turn. -/
theorem exists_ratio_order {p κ : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0)
    (hκ : κ = 1 ∨ κ = 2 ∨ κ = 3) :
    ∃ x : ℕ → ℕ, (∀ k < p, x k < p) ∧ (∀ k < p, ∀ l < p, x k = x l → k = l) ∧
      (∀ k, k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k % 2 = 1 → x (k + 1) = x k + κ ∨ x k = x (k + 1) + κ := by
  rcases hκ with rfl | rfl | rfl
  · exact ⟨id, fun k hk => hk, fun k _ l _ h => h, fun k _ => Or.inl rfl, fun k _ => Or.inl rfl⟩
  · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp | hp
    · obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ k, x k =
          if k % 4 = 2 then k + 1 else if k % 4 = 3 then k - 1 else k := ⟨_, fun _ => rfl⟩
      refine ⟨x, fun k hk => ?_, fun k hk l hl h => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
        simp only [hx] at * <;> split_ifs at * <;> omega
    · obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ k, x k =
          if k % 4 = 0 then k + 1 else if k % 4 = 1 then k - 1 else k := ⟨_, fun _ => rfl⟩
      refine ⟨x, fun k hk => ?_, fun k hk l hl h => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
        simp only [hx] at * <;> split_ifs at * <;> omega
  · rcases (by omega : p % 6 = 1 ∨ p % 6 = 5) with hp | hp
    · obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ k, x k =
          if k % 6 < 2 then k else if k % 6 < 4 then k + 2 else k - 2 := ⟨_, fun _ => rfl⟩
      refine ⟨x, fun k hk => ?_, fun k hk l hl h => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
        simp only [hx] at * <;> split_ifs at * <;> omega
    · obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ k, x k =
          if k % 6 < 2 then k + 2 else if k % 6 < 4 then k - 2 else k := ⟨_, fun _ => rfl⟩
      refine ⟨x, fun k hk => ?_, fun k hk l hl h => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
        simp only [hx] at * <;> split_ifs at * <;> omega

section Ratio

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
variable {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

omit [Fintype G] [DecidableEq G] in
/-- Two powers whose exponents differ by `d` differ by the `d`-th power, up to inverse. -/
private theorem pow_step (g : G) {a b d : ℕ} (h : b = a + d ∨ a = b + d) :
    (g ^ a)⁻¹ * g ^ b = g ^ d ∨ (g ^ a)⁻¹ * g ^ b = (g ^ d)⁻¹ := by
  rcases h with rfl | rfl
  · left; rw [pow_add, inv_mul_cancel_left]
  · right; rw [pow_add, mul_inv_rev, inv_mul_cancel_right]

/-- **Two steps of the kernel in a good ratio, seen from two levels.** The elements of `S` outside
the kernel are `c` and `c⁻¹`, and `S` has the step `n` of the kernel and the step
`c ^ b * n ^ κ * c ^ (-b)`, with `κ` one of `1`, `2`, `3` and `b < q < 2 b`. Then `mulCayley S` has a
fair traversal. -/
theorem IsPQ.fair_of_ratio (h : IsPQ p q φ) (hp : p.Prime) (hp3 : 3 < p) (hq2 : q ≠ 2)
    (S : Finset G) {n c : G} (hcS : c ∈ steps (S : Set G)) (hc : φ c ≠ 1)
    (hSc : ∀ s ∈ S, φ s ≠ 1 → s = c ∨ s = c⁻¹) (hnS : n ∈ steps (S : Set G)) (hn : φ n = 1)
    {b κ : ℕ} (hκ : κ = 1 ∨ κ = 2 ∨ κ = 3) (hb : b < q) (hqb : q < 2 * b)
    (hnS' : c ^ b * n ^ κ * (c ^ b)⁻¹ ∈ steps (S : Set G)) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h3 : p % 3 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
    omega
  obtain ⟨x, hx, hinj, hx0, hx1⟩ := exists_ratio_order hodd h3 hκ
  obtain ⟨g, hg⟩ : ∃ g, g = c ^ b * n * (c ^ b)⁻¹ := ⟨_, rfl⟩
  have hgκ : g ^ κ = c ^ b * n ^ κ * (c ^ b)⁻¹ := by rw [hg, conj_pow]
  have hφg : φ g = 1 := by rw [hg, map_mul, map_mul, hn, mul_one, map_inv, mul_inv_cancel]
  have hg1 : g ≠ 1 := by rw [hg, Ne, conj_eq_one_iff]; exact hnS.1
  have hord := h.orderOf_ker hp hφg hg1
  have hback : (c ^ b)⁻¹ * g * c ^ b = n := by rw [hg]; group
  rw [← hgκ] at hnS'
  have hφgκ : φ (g ^ κ) = 1 := by rw [map_pow, hφg, one_pow]
  refine h.fair_of_arc hp (by omega) hq2 S hcS hc hSc hnS' hφgκ hnS hn hb hqb
    (u := fun k => g ^ x k) (fun k => by rw [map_pow, hφg, one_pow])
    (fun k hk l hl hkl => hinj k hk l hl (pow_injOn_Iio_orderOf
      (by rw [hord]; exact hx k hk) (by rw [hord]; exact hx l hl) hkl))
    (fun k _ hk => ?_) fun k _ hk => pow_step g (hx1 k hk)
  rcases pow_step g (hx0 k hk) with h1 | h1
  · left; simp only [h1, pow_one, hback]
  · right; simp only [h1, pow_one]; rw [← hback]; group

end Ratio

/-- **Two steps of order `p` in a good ratio, seen from two levels.** Let `G` be a non-abelian group
of order `p q`, with `q < p` primes and `q ≠ 2`, and `S` a set that generates `G`. Suppose that `S`
has an element `n` of order `p`, an element `c` of order `q`, the element `c ^ j * n ^ κ * (c ^ j)⁻¹`
or its inverse, with `κ` one of `1`, `2`, `3` and `j` not a multiple of `q`, and no element but `1`,
`c`, `c⁻¹` in the subgroup of `c`. Then `mulCayley S` has a nonempty list of Hamiltonian paths that
use every edge the same positive number of times.

The case `κ = 1` is `fair_order_pq_of_conj_pow`. The last hypothesis is used only when the elements
of order `q` of `S` all lie in the subgroup of `c`; otherwise `fair_order_pq` applies. -/
theorem fair_order_pq_of_ratio {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    {n c : G} (hnS : n ∈ S) (hn : orderOf n = p) (hcS : c ∈ S) (hc : orderOf c = q)
    {j κ : ℕ} (hj : ¬ q ∣ j) (hκ : κ = 1 ∨ κ = 2 ∨ κ = 3)
    (hconj : c ^ j * n ^ κ * (c ^ j)⁻¹ ∈ S ∨ (c ^ j * n ^ κ * (c ^ j)⁻¹)⁻¹ ∈ S)
    (hone : ∀ s ∈ S, s ∈ Subgroup.zpowers c → s = 1 ∨ s = c ∨ s = c⁻¹) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  by_cases hline : ∃ H : Subgroup G, Nat.card H = q ∧ ∀ s ∈ S, orderOf s = q → s ∈ H
  swap
  · exact fair_order_pq hp hq hqp hq2 hG hnc S hline
  obtain ⟨H, hH, hSH⟩ := hline
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hc
    exact hq.one_lt.ne hc
  have hHc : Subgroup.zpowers c = H := zpowers_eq_of_prime_card hH hq (hSH c hcS hc) hc1
  refine fair_order_pq_of_line hp hq hqp hq2 hG hnc S hS fun φ h _ _ _ _ _ => ?_
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hn
    exact hp.one_lt.ne hn
  have hφn : φ n = 1 := by
    by_contra h1
    have h2 := orderOf_dvd_of_pow_eq_one (h.pow_eq_one h1)
    rw [hn] at h2
    exact absurd (Nat.le_of_dvd hq.pos h2) (by omega)
  have hφc : φ c ≠ 1 := fun h1 => by
    have h2 := h.orderOf_ker hp h1 hc1
    omega
  have hSc : ∀ s ∈ S, φ s ≠ 1 → s = c ∨ s = c⁻¹ := fun s hs hs1 => by
    have hs1' : s ≠ 1 := fun h1 => hs1 (by rw [h1, map_one])
    exact (hone s hs (hHc ▸ hSH s hs (orderOf_eq_prime (h.pow_eq_one hs1) hs1'))).resolve_left hs1'
  have hnκ : n ^ κ ≠ 1 := fun h1 => by
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hn] at h2
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
  have hy : c ^ j * n ^ κ * (c ^ j)⁻¹ ∈ steps (S : Set G) :=
    ⟨by rwa [Ne, conj_eq_one_iff], hconj⟩
  have hnΓ : n ∈ steps (S : Set G) := ⟨hn1, Or.inl hnS⟩
  -- the exponent, reduced modulo `q`
  have hcj : c ^ j = c ^ (j % q) := by rw [← hc, pow_mod_orderOf]
  have hj0 : 0 < j % q := Nat.pos_of_ne_zero fun h1 => hj (Nat.dvd_of_mod_eq_zero h1)
  have hjq := Nat.mod_lt j hq.pos
  rw [hcj] at hy
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  rcases lt_or_ge q (2 * (j % q)) with hi | hi
  · exact h.fair_of_ratio hp (by omega) hq2 S ⟨hc1, Or.inl hcS⟩ hφc hSc hnΓ hφn hκ hjq hi hy
  · -- the same levels, counted by `c⁻¹`
    have hinv : (c⁻¹) ^ (q - j % q) = c ^ (j % q) := by
      rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, show q - j % q + j % q = q by omega, ← hc,
        pow_orderOf_eq_one]
    exact h.fair_of_ratio hp (by omega) hq2 S ⟨inv_ne_one.2 hc1, Or.inr (by rwa [inv_inv])⟩
      (by rwa [map_inv, inv_ne_one]) (fun s hs hs1 => by rw [inv_inv]; exact (hSc s hs hs1).symm)
      hnΓ hφn hκ (b := q - j % q) (by omega) (by omega) (by rwa [hinv])

/-- **When `2` or `3` is a power of the multiplier, up to sign.** Let `G` be a non-abelian group of
order `p q`, with `q < p` primes and `q ≠ 2`, and `S` a set that generates `G`, with an element `n`
of order `p`, an element `c` of order `q`, and no element but `1`, `c`, `c⁻¹` in the subgroup of `c`.
If some conjugate `c ^ j * n * (c ^ j)⁻¹` is `n ^ 2`, `n ^ 3` or the inverse of one of them, then
`mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same positive number
of times. The pair `S = {n, c}` is included. -/
theorem fair_order_pq_of_power {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    {n c : G} (hnS : n ∈ S) (hn : orderOf n = p) (hcS : c ∈ S) (hc : orderOf c = q)
    {j κ : ℕ} (hκ : κ = 2 ∨ κ = 3)
    (hpow : c ^ j * n * (c ^ j)⁻¹ = n ^ κ ∨ c ^ j * n * (c ^ j)⁻¹ = (n ^ κ)⁻¹)
    (hone : ∀ s ∈ S, s ∈ Subgroup.zpowers c → s = 1 ∨ s = c ∨ s = c⁻¹) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  -- `c ^ j` is not `1`, since `n` is neither `n ^ κ` nor its inverse
  have hj : ¬ q ∣ j := fun h1 => by
    rw [orderOf_dvd_iff_pow_eq_one.1 (hc ▸ h1), one_mul, inv_one, mul_one] at hpow
    have h2 : orderOf n ∣ κ - 1 ∨ orderOf n ∣ κ + 1 := by
      rcases hpow with h2 | h2
      · left
        rw [orderOf_dvd_iff_pow_eq_one]
        rcases hκ with rfl | rfl
        · simpa [pow_succ] using h2
        · simpa [pow_succ, mul_assoc] using h2
      · right
        rw [orderOf_dvd_iff_pow_eq_one, pow_succ]
        nth_rewrite 2 [h2]
        exact mul_inv_cancel _
    rw [hn] at h2
    rcases h2 with h2 | h2
    · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    · have h3 := Nat.le_of_dvd (by omega) h2
      obtain rfl : p = 4 := by omega
      exact absurd hp (by decide)
  have hjq : ¬ q ∣ (q - 1) * j := fun h1 => by
    rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
    · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    · exact hj h2
  have hback : c ^ ((q - 1) * j) = (c ^ j)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, ← Nat.succ_mul, show (q - 1).succ = q by omega, pow_mul,
      ← hc, pow_orderOf_eq_one, one_pow]
  refine fair_order_pq_of_ratio hp hq hqp hq2 hG hnc S hS hnS hn hcS hc hjq (Or.inr hκ) ?_ hone
  rw [hback, inv_inv]
  rcases hpow with h1 | h1
  · left; rw [← h1]; convert hnS using 1; group
  · right; rw [show n ^ κ = (c ^ j * n * (c ^ j)⁻¹)⁻¹ by rw [h1, inv_inv]]; convert hnS using 1; group

end FairOrderPQ
