module

public import MusicConjectures.Paths.FairLineMix
public import MusicConjectures.Paths.FairOrderPQCoords
public import MusicConjectures.Paths.TurningOrder

/-!
# Fair traversals for every generating set of the groups of order `3p`

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "One line outside N") for the
non-abelian groups `G` of order `p q`, `q < p` odd primes, with normal subgroup `N` of order `p`.
`FairOrderPQ.lean` treats the sets `S` whose elements outside `N` do not all lie in one subgroup of
order `q`. Here they all do, and `S` meets `N`.

**Theorem** (`fair_order_three_mul_prime`). For `q = 3`, every set `S` that generates `G` gives a
Cayley graph with a nonempty list of Hamiltonian paths using every edge equally often.

**Theorem** (`fair_order_pq_of_turning`). The same for any `q`, if `ℤ/p` has a turning order
(`TurningOrder.HasTurningOrder`) for every `t ≠ 1` with `t ^ q = 1`. That hypothesis is proved for
`q = 3` (`TurningOrder.hasTurningOrder_three`) and open in general for `q ≥ 5`;
`FairOrderPQSmall.lean` proves it for `p q < 2000`, from tables.

Proof. For `c` outside `N` and `n ≠ 1` in `N`, the elements are `n ^ x * c ^ i`, `x` modulo `p`, `i`
modulo `q`, and `c ^ i * n = n ^ (r ^ i) * c ^ i` for some `r`. From `n ^ x * c ^ i` a step `n` or
`n⁻¹` changes `x` by `± r ^ i`. So a turning order for `r` gives a Hamiltonian path that walks each
of the `p` cosets `n ^ x ⟨c⟩` whole, by `c` or by `c⁻¹`, and changes coset by `n` or `n⁻¹`
(`IsPQ.exists_path_line`): it uses `c` `p (q - 1)` times and `n` `p - 1` times. The path that walks
the cosets of `N` (`IsPQ.exists_path_ker`) uses `n` `q (p - 1)` times and `c` `q - 1` times. A
mixture of the two kinds uses all colours equally (`IsPQ.fair_of_pairs`, `FairLineMix.lean`).

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley TurningOrder

variable {G : Type*} [Group G] {p q : ℕ}

variable [Fintype G] [DecidableEq G]

section Line

variable {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

/-- **The path that walks each coset of `⟨c⟩`** by `c` or `c⁻¹` and steps by `n` or `n⁻¹` between
cosets, from a turning order of `ℤ/p`. -/
theorem IsPQ.exists_path_line (h : IsPQ p q φ) (hp : p.Prime)
    (hturn : ∀ t : ZMod p, t ≠ 1 → t ^ q = 1 → HasTurningOrder p q t) {Γ : Set G} {n c : G}
    (hn : φ n = 1) (hn1 : n ≠ 1) (hc : φ c ≠ 1) (hnΓ : n ∈ Γ) (hnΓ' : n⁻¹ ∈ Γ) (hcΓ : c ∈ Γ)
    (hcΓ' : c⁻¹ ∈ Γ) :
    ∃ w, IsCosetPath Γ ⊤ w ∧ ∀ x : Finset G, (n⁻¹ ∈ x ↔ n ∈ x) → (c⁻¹ ∈ x ↔ c ∈ x) →
      cnt x w (Fintype.card G - 1) =
        (p - 1) * (if n ∈ x then 1 else 0) + p * (q - 1) * (if c ∈ x then 1 else 0) := by
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hq0 : 0 < q := hq.1.pos
  have hneq : NeZero q := ⟨hq0.ne'⟩
  have hcq : c ^ q = 1 := h.pow_eq_one hc
  obtain ⟨r, hr1, hrq, hconj⟩ := h.exists_conj hp hn hn1 hc
  obtain ⟨x, l, hx, hl, hstep⟩ := hturn r hr1 hrq
  -- the direction in which the `k`-th coset is walked
  have hσ : ∀ k, ∃ σ : ZMod q, (σ = 1 ∨ σ = -1) ∧ l (k + 1) = l k - σ := by
    intro k
    rcases hl k with h1 | h1
    · exact ⟨-1, Or.inr rfl, by rw [h1, sub_neg_eq_add]⟩
    · exact ⟨1, Or.inl rfl, h1⟩
  choose σ hσ1 hσ2 using hσ
  let f : ℕ → G := fun i =>
    pt n c (x (i / q)) (l (i / q) + σ (i / q) * ((i % q : ℕ) : ZMod q))
  have hσc : ∀ k, zpw c (σ k) = c ∨ zpw c (σ k) = c⁻¹ := by
    intro k
    rcases hσ1 k with h1 | h1
    · left; rw [h1, zpw_one hq.1.one_lt]
    · right; rw [h1, zpw_neg hcq, zpw_one hq.1.one_lt]
  -- the steps inside a coset
  have hin : ∀ i, i % q + 1 < q → (f i)⁻¹ * f (i + 1) = zpw c (σ (i / q)) := by
    intro i hi
    obtain ⟨h1, h2⟩ := div_mod_succ_of_lt hq0 hi
    simp only [f]
    rw [h1, h2, h.pt_inv_mul_pt hc, Nat.cast_succ]
    congr 1; ring
  -- the steps between cosets
  have hout : ∀ i, i % q + 1 = q → i / q + 1 < p →
      (f i)⁻¹ * f (i + 1) = n ∨ (f i)⁻¹ * f (i + 1) = n⁻¹ := by
    intro i hi hk
    obtain ⟨h1, h2⟩ := div_mod_succ_of_eq hq0 hi
    have h3 : l (i / q) + σ (i / q) * ((i % q : ℕ) : ZMod q) = l (i / q + 1) := by
      have : ((i % q : ℕ) : ZMod q) + 1 = 0 := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hi, ZMod.natCast_self]
      rw [hσ2]; linear_combination σ (i / q) * this
    simp only [f]
    rw [h1, h2, h3, Nat.cast_zero, mul_zero, add_zero]
    rcases hstep _ hk with h5 | h5 <;> rw [h5]
    · exact Or.inl (h.pt_step hp hn hn1 hconj _ _).1
    · exact Or.inr (h.pt_step hp hn hn1 hconj _ _).2
  have hdiv : ∀ i, i < Fintype.card G → i / q < p := fun i hi => by
    rwa [Nat.div_lt_iff_lt_mul hq0, ← h.card]
  have hdiv' : ∀ i, i % q + 1 = q → i + 1 < Fintype.card G → i / q + 1 < p := fun i h1 hi => by
    rw [← (div_mod_succ_of_eq hq0 h1).1]; exact hdiv _ hi
  have hmod : ∀ i, i % q + 1 < q ∨ i % q + 1 = q := fun i => by
    have := Nat.mod_lt i hq0; omega
  have hfinj : ∀ i < Fintype.card G, ∀ j < Fintype.card G, f i = f j → i = j := by
    intro i hi j hj hij
    have h1 := (h.pt_bijective hp hn hn1 hc).1 (a₁ := (_, _)) (a₂ := (_, _)) hij
    have h3 := hx _ (hdiv i hi) _ (hdiv j hj) (congrArg Prod.fst h1)
    have h2 := congrArg Prod.snd h1
    simp only [h3] at h2
    have h4 : ((i % q : ℕ) : ZMod q) = (j % q : ℕ) := by
      have h5 := add_left_cancel h2
      rcases hσ1 (j / q) with h6 | h6 <;> rw [h6] at h5
      · simpa using h5
      · simpa using h5
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod] at h4
    rw [← Nat.mod_add_div i q, ← Nat.mod_add_div j q, h3, h4]
  obtain ⟨hpath, hcnt⟩ := isCosetPath_translate (Γ := Γ) (f := f) (fun i hi => by
    rcases hmod i with h1 | h1
    · rw [hin i h1]
      rcases hσc (i / q) with h2 | h2 <;> rw [h2] <;> assumption
    · rcases hout i h1 (hdiv' i h1 hi) with h2 | h2 <;> rw [h2] <;> assumption) hfinj
  refine ⟨_, hpath, fun X hnX hcX => ?_⟩
  rw [hcnt, cnt]
  let g : ℕ → ℕ := fun u => if u + 1 < q then (if c ∈ X then 1 else 0) else if n ∈ X then 1 else 0
  have h1 : ∀ i ∈ range (Fintype.card G - 1), (if (f i)⁻¹ * f (i + 1) ∈ X then 1 else 0) =
      g (i % q) := by
    intro i hi
    have hi' : i + 1 < Fintype.card G := by have := mem_range.1 hi; omega
    rcases hmod i with h1 | h1
    · simp only [g, ite_eq_left h1, hin i h1]
      rcases hσc (i / q) with h2 | h2 <;> simp only [h2, hcX]
    · simp only [g, ite_eq_right h1.not_lt]
      rcases hout i h1 (hdiv' i h1 hi') with h2 | h2 <;> simp only [h2, hnX]
  rw [sum_congr rfl h1]
  obtain ⟨b, hb⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have h2 := sum_range_mod g q p
  have h3 : p * q = (p * q - 1) + 1 := by have := Nat.mul_pos hp.pos hq0; omega
  have h4 : (p * q - 1) % q = b := by
    have : p * q - 1 = p' * q + b := by rw [hp', Nat.succ_mul]; omega
    rw [this]; exact (div_mod_add (by omega)).2
  have hgb : g b = if n ∈ X then 1 else 0 := ite_eq_right (by omega)
  have hgu : ∀ u ∈ range b, g u = if c ∈ X then 1 else 0 := fun u hu =>
    ite_eq_left (by have := mem_range.1 hu; omega)
  have h5 : ∑ u ∈ range q, g u = b * (if c ∈ X then 1 else 0) + if n ∈ X then 1 else 0 := by
    rw [hb, sum_range_succ, hgb, sum_congr rfl hgu, sum_const, card_range, smul_eq_mul]
  rw [h3, sum_range_succ, h4, h5, hgb] at h2
  rw [h.card]
  have e1 : p - 1 = p' := by omega
  have e2 : q - 1 = b := by omega
  rw [e1, e2]
  have e3 : p * (b * (if c ∈ X then 1 else 0) + if n ∈ X then 1 else 0) =
      (p' * (if n ∈ X then 1 else 0) + p * b * (if c ∈ X then 1 else 0)) +
        if n ∈ X then 1 else 0 := by
    nth_rw 1 3 [hp']; rw [hp']; ring
  exact Nat.add_right_cancel (h2.trans e3)

/-- **The mixture.** All the elements of `S` outside the kernel lie in one subgroup of order `q`,
and `S` has an element outside the kernel and one other than `1` in it. With turning orders of
`ℤ/p`, `mulCayley S` has a fair traversal. -/
theorem IsPQ.fair_of_line (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hturn : ∀ t : ZMod p, t ≠ 1 → t ^ q = 1 → HasTurningOrder p q t) (S : Finset G)
    (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, φ s ≠ 1 → s ∈ H)
    (hout : ∃ s ∈ S, φ s ≠ 1) (hin : ∃ s ∈ S, φ s = 1 ∧ s ≠ 1) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  refine h.fair_of_pairs hp hp2 hq2 S H hH hSH hout hin fun F hno n c hnS hn hcS hc => ?_
  have hinv : ∀ {g}, g ∈ steps (S : Set G) → g⁻¹ ∈ steps (S : Set G) := fun {g} hg =>
    ⟨inv_ne_one.2 hg.1, by rw [inv_inv]; exact hg.2.symm⟩
  obtain ⟨w, hw, hcnt⟩ := h.exists_path_line hp hturn hn hnS.1 hc hnS (hinv hnS) hcS (hinv hcS)
  have h1 := hno w hw
  rw [sum_colours_two S F n c (p - 1) (p * (q - 1)) _ (pair_mem_colours hnS)
    (pair_mem_colours hcS) fun x hx => by
      rw [hcnt x (inv_mem_colour hx) (inv_mem_colour hx)]
      push_cast [Nat.cast_sub hq.1.pos, Nat.cast_sub hp.pos]; ring] at h1
  have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (lt_of_le_of_ne hq.1.two_le hq2.symm : 2 < q)
  have hp1 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  refine ⟨_, _, by nlinarith, ?_, h1⟩
  nlinarith

end Line

/-- **Every generating set of a non-abelian group of order `p q`, given turning orders.** Let `G` be
a non-abelian group of order `p q`, with `q < p` primes and `q ≠ 2`, and `S` a set that generates
`G`. If `ℤ/p` has a turning order for every `t ≠ 1` with `t ^ q = 1`, then `mulCayley S` has a
nonempty list of Hamiltonian paths that use every edge the same positive number of times. -/
theorem fair_order_pq_of_turning {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hturn : ∀ t : ZMod p, t ≠ 1 → t ^ q = 1 → HasTurningOrder p q t) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  have := hq.two_le
  exact fair_order_pq_of_line hp hq hqp hq2 hG hnc S hS fun φ h H hH hSH hout hin =>
    h.fair_of_line hp (by omega) hq2 hturn S H hH hSH hout hin

/-- **Fair traversals for the groups of order `3p`.** Let `G` be a non-abelian group of order `3p`,
with `p > 3` prime, and `S` any set that generates `G`. Then `mulCayley S` has a nonempty list of
Hamiltonian paths that use every edge the same positive number of times. -/
theorem fair_order_three_mul_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hG : Fintype.card G = 3 * p)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hp' : Fact p.Prime := ⟨hp⟩
  refine fair_order_pq_of_turning hp Nat.prime_three hp3 (by norm_num) (hG.trans (mul_comm _ _))
    hnc S hS fun t ht1 ht3 => ?_
  refine hasTurningOrder_three (hp.odd_of_ne_two (by omega)) hp.one_lt t ?_
  refine (mul_eq_zero.1 (?_ : (t - 1) * (t ^ 2 + t + 1) = 0)).resolve_left (sub_ne_zero.2 ht1)
  linear_combination ht3

end FairOrderPQ
