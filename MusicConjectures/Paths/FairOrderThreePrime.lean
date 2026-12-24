module

public import MusicConjectures.Paths.FairOrderPQ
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
`FairOrderPQSmall.lean` proves it for `p q < 1000`, from tables.

Proof. For `c` outside `N` and `n ≠ 1` in `N`, the elements are `n ^ x * c ^ i`, `x` modulo `p`, `i`
modulo `q`, and `c ^ i * n = n ^ (r ^ i) * c ^ i` for some `r`. From `n ^ x * c ^ i` a step `n` or
`n⁻¹` changes `x` by `± r ^ i`. So a turning order for `r` gives a Hamiltonian path that walks each
of the `p` cosets `n ^ x ⟨c⟩` whole, by `c` or by `c⁻¹`, and changes coset by `n` or `n⁻¹`
(`IsPQ.exists_path_line`): it uses `c` `p (q - 1)` times and `n` `p - 1` times. The path that walks
the cosets of `N` (`IsPQ.exists_path_ker`) uses `n` `q (p - 1)` times and `c` `q - 1` times. A
mixture of the two kinds uses all colours equally, by duality (`fair_of_dual`).

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley TurningOrder

variable {G : Type*} [Group G] {p q : ℕ}

/-! ### Powers with exponents modulo `N` -/

/-- The power of `g` with an exponent modulo `N`; in use `g ^ N = 1`. -/
def zpw {N : ℕ} (g : G) (x : ZMod N) : G := g ^ x.val

section Powers

variable {N : ℕ} {g : G}

theorem zpw_zero : zpw g (0 : ZMod N) = 1 := by rw [zpw, ZMod.val_zero, pow_zero]

theorem zpw_one (hN : 1 < N) : zpw g (1 : ZMod N) = g := by
  have : Fact (1 < N) := ⟨hN⟩
  rw [zpw, ZMod.val_one, pow_one]

theorem zpw_add [NeZero N] (hg : g ^ N = 1) (x y : ZMod N) :
    zpw g (x + y) = zpw g x * zpw g y := by
  rw [zpw, zpw, zpw, ZMod.val_add, ← pow_eq_pow_mod _ hg, pow_add]

theorem zpw_neg [NeZero N] (hg : g ^ N = 1) (x : ZMod N) : zpw g (-x) = (zpw g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← zpw_add hg, neg_add_cancel, zpw_zero])

theorem zpw_inj [NeZero N] (hg : orderOf g = N) {x y : ZMod N} (h : zpw g x = zpw g y) : x = y :=
  ZMod.val_injective N (pow_injOn_Iio_orderOf (by rw [hg]; exact ZMod.val_lt x)
    (by rw [hg]; exact ZMod.val_lt y) h)

end Powers

variable [Fintype G] [DecidableEq G]

/-- An enumeration of the group with steps in `Γ`, moved to start at `1`, is a Hamiltonian path
with the same count of each colour. -/
theorem isCosetPath_translate {Γ : Set G} {f : ℕ → G}
    (hstep : ∀ i, i + 1 < Fintype.card G → (f i)⁻¹ * f (i + 1) ∈ Γ)
    (hinj : ∀ i < Fintype.card G, ∀ j < Fintype.card G, f i = f j → i = j) :
    IsCosetPath Γ ⊤ (fun i => (f 0)⁻¹ * f i) ∧
      ∀ (x : Finset G) (M : ℕ), cnt x (fun i => (f 0)⁻¹ * f i) M = cnt x f M := by
  have hs : ∀ i, ((f 0)⁻¹ * f i)⁻¹ * ((f 0)⁻¹ * f (i + 1)) = (f i)⁻¹ * f (i + 1) := fun i => by
    group
  refine ⟨⟨inv_mul_cancel _, fun i hi => ?_, fun _ _ => Subgroup.mem_top _, fun i hi j hj h => ?_⟩,
    fun x M => by simp only [cnt, hs]⟩
  · rw [card_top] at hi
    simp only [hs]; exact hstep i hi
  · rw [card_top] at hi hj
    exact hinj i hi j hj (mul_left_cancel h)

section Line

variable {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

omit [DecidableEq G] in
/-- **Conjugation.** `c ^ i` moves past `n ^ y` by multiplying `y` with `r ^ i`, where `r ≠ 1` and
`r ^ q = 1` modulo `p`. -/
theorem IsPQ.exists_conj (h : IsPQ p q φ) (hp : p.Prime) {n c : G} (hn : φ n = 1) (hn1 : n ≠ 1)
    (hc : φ c ≠ 1) : ∃ r : ZMod p, r ≠ 1 ∧ r ^ q = 1 ∧
      ∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i := by
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hord : orderOf n = p := by
    rw [← Nat.card_zpowers, zpowers_eq_ker h.card_ker hp hn hn1, h.card_ker]
  have hnp : n ^ p = 1 := hord ▸ pow_orderOf_eq_one n
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, zpw n r = c * n * c⁻¹ := by
    have h1 : c * n * c⁻¹ ∈ Subgroup.zpowers n := by
      rw [zpowers_eq_ker h.card_ker hp hn hn1, MonoidHom.mem_ker, map_mul, map_mul, hn, mul_one,
        map_inv, mul_inv_cancel]
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 h1)
    exact ⟨(k : ZMod p), by rw [zpw, ZMod.val_natCast, ← pow_eq_pow_mod _ hnp]; exact hk⟩
  have h1 : ∀ y : ZMod p, c * zpw n y = zpw n (r * y) * c := by
    intro y
    have h2 : n ^ r.val = c * n * c⁻¹ := hr
    rw [zpw, zpw, ZMod.val_mul, ← pow_eq_pow_mod _ hnp, pow_mul, h2, conj_pow,
      inv_mul_cancel_right]
  have h2 : ∀ (i : ℕ) (y : ZMod p), c ^ i * zpw n y = zpw n (r ^ i * y) * c ^ i := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih => intro y; rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc, ← pow_succ,
        ← mul_assoc, ← pow_succ]
  refine ⟨r, fun h3 => hn1 (h.free c n hc hn ?_), ?_, h2⟩
  · rw [h3, zpw_one hp.one_lt] at hr
    nth_rw 2 [hr]; rw [inv_mul_cancel_right]
  · have h3 := h2 q 1
    rw [h.pow_eq_one hc, one_mul, mul_one, mul_one] at h3
    exact (zpw_inj hord h3).symm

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
  have hord : orderOf n = p := by
    rw [← Nat.card_zpowers, zpowers_eq_ker h.card_ker hp hn hn1, h.card_ker]
  have hnp : n ^ p = 1 := hord ▸ pow_orderOf_eq_one n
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
    zpw n (x (i / q)) * zpw c (l (i / q) + σ (i / q) * ((i % q : ℕ) : ZMod q))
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
    rw [h1, h2, Nat.cast_succ, mul_add, mul_one, ← add_assoc, zpw_add hcq (_ + _) (σ _)]
    group
  -- the steps between cosets
  have hout : ∀ i, i % q + 1 = q → i / q + 1 < p →
      (f i)⁻¹ * f (i + 1) = n ∨ (f i)⁻¹ * f (i + 1) = n⁻¹ := by
    intro i hi hk
    obtain ⟨h1, h2⟩ := div_mod_succ_of_eq hq0 hi
    have h3 : l (i / q) + σ (i / q) * ((i % q : ℕ) : ZMod q) = l (i / q + 1) := by
      have : ((i % q : ℕ) : ZMod q) + 1 = 0 := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hi, ZMod.natCast_self]
      rw [hσ2]; linear_combination σ (i / q) * this
    have h4 : ∀ y : ZMod p, zpw c (l (i / q + 1)) * zpw n y =
        zpw n (r ^ (l (i / q + 1)).val * y) * zpw c (l (i / q + 1)) := fun y => hconj _ y
    simp only [f]
    rw [h1, h2, h3, Nat.cast_zero, mul_zero, add_zero]
    rcases hstep _ hk with h5 | h5
    · left
      have h6 := h4 1
      rw [mul_one, zpw_one hp.one_lt] at h6
      rw [h5, zpw_add hnp, mul_assoc, ← h6]
      group
    · right
      have h6 := h4 (-1)
      rw [mul_neg, mul_one, zpw_neg hnp, zpw_neg hnp, zpw_one hp.one_lt] at h6
      rw [h5, sub_eq_add_neg, zpw_add hnp, zpw_neg hnp, mul_assoc, ← h6]
      group
  have hdiv : ∀ i, i < Fintype.card G → i / q < p := fun i hi => by
    rwa [Nat.div_lt_iff_lt_mul hq0, ← h.card]
  have hdiv' : ∀ i, i % q + 1 = q → i + 1 < Fintype.card G → i / q + 1 < p := fun i h1 hi => by
    rw [← (div_mod_succ_of_eq hq0 h1).1]; exact hdiv _ hi
  have hmod : ∀ i, i % q + 1 < q ∨ i % q + 1 = q := fun i => by
    have := Nat.mod_lt i hq0; omega
  have hfinj : ∀ i < Fintype.card G, ∀ j < Fintype.card G, f i = f j → i = j := by
    intro i hi j hj hij
    have hφ : ∀ (y : ZMod p) (z : ZMod q), φ (zpw n y * zpw c z) = φ c ^ z.val := fun y z => by
      rw [map_mul, zpw, zpw, map_pow, map_pow, hn, one_pow, one_mul]
    have h1 := congrArg φ hij
    simp only [f, hφ] at h1
    have h2 := ZMod.val_injective q (pow_inj hc (ZMod.val_lt _) (ZMod.val_lt _) h1)
    simp only [f] at hij
    rw [h2] at hij
    have h3 := hx _ (hdiv i hi) _ (hdiv j hj) (zpw_inj hord (mul_right_cancel hij))
    rw [h3] at h2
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
  classical
  obtain ⟨n0, hn0S, hn0, hn01⟩ := hin
  obtain ⟨s0, hs0S, hs0⟩ := hout
  have hq0 : 0 < q := hq.1.pos
  refine fair_of_dual S ⟨n0, hn0S, hn01⟩ fun F hF => ?_
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  set Γ := steps (S : Set G)
  have hΓ : ∀ c ∈ colours S, ∀ x ∈ c, x ∈ Γ := fun c hc x hx => mem_steps_of_mem_colour hc hx
  have hself : ∀ g : G, g ∈ ({g, g⁻¹} : Finset G) := fun g => mem_insert_self _ _
  have hself' : ∀ g : G, g⁻¹ ∈ ({g, g⁻¹} : Finset G) := fun g =>
    mem_insert_of_mem (mem_singleton_self _)
  -- a colour lies in the kernel or outside it
  let O := (colours S).filter fun c => ∀ x ∈ c, φ x ≠ 1
  let M := (colours S).filter fun c => ¬ ∀ x ∈ c, φ x ≠ 1
  have hOS : O ⊆ colours S := filter_subset _ _
  have hMS : M ⊆ colours S := filter_subset _ _
  have hO : ∀ c ∈ O, ∀ x ∈ c, φ x ≠ 1 := fun c hc => (mem_filter.1 hc).2
  have hM : ∀ c ∈ M, ∀ x ∈ c, φ x = 1 := by
    intro c hc x hx
    obtain ⟨hcS, hex⟩ := mem_filter.1 hc
    by_contra h1
    refine hex fun y hy => ?_
    rw [colour_eq hcS hx] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h1
    · rwa [map_inv, Ne, inv_eq_one]
  have hO1 : 1 ≤ O.card := card_pos.2 ⟨{s0, s0⁻¹}, mem_filter.2
    ⟨mem_colours.2 ⟨s0, hs0S, fun h1 => hs0 (by rw [h1, map_one]), rfl⟩, fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hs0
      · rwa [map_inv, Ne, inv_eq_one]⟩⟩
  have hM1 : 1 ≤ M.card := card_pos.2 ⟨{n0, n0⁻¹}, mem_filter.2
    ⟨mem_colours.2 ⟨n0, hn0S, hn01, rfl⟩, fun hall => hall n0 (hself n0) hn0⟩⟩
  have hMcard : 2 * M.card + 1 ≤ p := by
    have := two_mul_card_colours h hp hp2 hq2 hMS φ.ker (fun c hc x hx => hM c hc x hx) {1}
      (by simp) (fun c hc x hx => by
        rw [mem_singleton]; rintro rfl; exact one_notMem_colour (hMS hc) hx)
    rwa [h.card_ker, card_singleton] at this
  have hOcard : 2 * O.card + 1 ≤ q := by
    have := two_mul_card_colours h hp hp2 hq2 hOS H (fun c hc x hx => by
        obtain ⟨g, hg, -, rfl⟩ := mem_colours.1 (hOS hc)
        have hgH := hSH g hg (hO _ hc g (hself g))
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hgH
        · exact H.inv_mem hgH) {1}
      (by simp [one_mem]) (fun c hc x hx => by
        rw [mem_singleton]; rintro rfl; exact one_notMem_colour (hOS hc) hx)
    rwa [hH, card_singleton] at this
  -- the two kinds of paths
  have hker : ∀ m ∈ M, ∀ c ∈ O, (q * (p - 1) : ℚ) * F m + (q - 1) * F c ≤ 0 := by
    intro m hm c hc
    obtain ⟨n, -, hn1, rfl⟩ := mem_colours.1 (hMS hm)
    obtain ⟨s, -, -, rfl⟩ := mem_colours.1 (hOS hc)
    obtain ⟨w, hw, hcnt⟩ := h.exists_path_ker hp (Γ := Γ) (hM _ hm n (hself n)) hn1
      (hO _ hc s (hself s)) (hΓ _ (hMS hm) _ (hself n)) (hΓ _ (hOS hc) _ (hself s))
    have h1 := hno w hw
    rwa [sum_colours_two S F n s (q * (p - 1)) (q - 1) _ (hMS hm) (hOS hc) fun x _ => by
      rw [hcnt x]; push_cast [Nat.cast_sub hq0, Nat.cast_sub hp.pos]; ring] at h1
  have hline : ∀ m ∈ M, ∀ c ∈ O, (p - 1 : ℚ) * F m + (p * (q - 1)) * F c ≤ 0 := by
    intro m hm c hc
    obtain ⟨n, -, hn1, rfl⟩ := mem_colours.1 (hMS hm)
    obtain ⟨s, -, -, rfl⟩ := mem_colours.1 (hOS hc)
    obtain ⟨w, hw, hcnt⟩ := h.exists_path_line hp hturn (Γ := Γ) (hM _ hm n (hself n)) hn1
      (hO _ hc s (hself s)) (hΓ _ (hMS hm) _ (hself n)) (hΓ _ (hMS hm) _ (hself' n))
      (hΓ _ (hOS hc) _ (hself s)) (hΓ _ (hOS hc) _ (hself' s))
    have h1 := hno w hw
    rwa [sum_colours_two S F n s (p - 1) (p * (q - 1)) _ (hMS hm) (hOS hc) fun x hx => by
      rw [hcnt x (inv_mem_colour hx) (inv_mem_colour hx)]
      push_cast [Nat.cast_sub hq0, Nat.cast_sub hp.pos]; ring] at h1
  have hdouble : ∀ α β : ℚ, (∀ m ∈ M, ∀ c ∈ O, α * F m + β * F c ≤ 0) →
      O.card * α * ∑ m ∈ M, F m + M.card * β * ∑ c ∈ O, F c ≤ 0 := by
    intro α β hαβ
    have : ∑ m ∈ M, ∑ c ∈ O, (α * F m + β * F c) ≤ 0 :=
      sum_nonpos fun m hm => sum_nonpos fun c hc => hαβ m hm c hc
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at this
    linarith
  have i1 := hdouble _ _ hker
  have i2 := hdouble _ _ hline
  have htot : ∑ c ∈ colours S, (c.card : ℚ) * F c = 2 * (∑ m ∈ M, F m + ∑ c ∈ O, F c) := by
    rw [add_comm, show ∑ c ∈ O, F c + ∑ c ∈ M, F c = ∑ c ∈ colours S, F c from
      sum_filter_add_sum_filter_not _ _ F, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨g, -, hg, rfl⟩ := mem_colours.1 hc
    rw [card_pair (h.ne_inv hp hp2 hq2 hg)]; norm_num
  rw [htot] at hF
  set X := ∑ m ∈ M, F m
  set Y := ∑ c ∈ O, F c
  have hM' : 2 * (M.card : ℚ) + 1 ≤ p := by exact_mod_cast hMcard
  have hO' : 2 * (O.card : ℚ) + 1 ≤ q := by exact_mod_cast hOcard
  have hM1' : (1 : ℚ) ≤ M.card := by exact_mod_cast hM1
  have hO1' : (1 : ℚ) ≤ O.card := by exact_mod_cast hO1
  -- the weights of the mixture
  have hU : (0 : ℚ) < p * (q - 1) * M.card - (p - 1) * O.card := by
    have h1 : (p - 1 : ℚ) * O.card ≤ (p - 1) * (q - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (p * (q - 1) : ℚ) * 1 ≤ p * (q - 1) * M.card :=
      mul_le_mul_of_nonneg_left hM1' (mul_nonneg (by linarith) (by linarith))
    linarith
  have hV : (0 : ℚ) < q * (p - 1) * O.card - (q - 1) * M.card := by
    have h1 : (q - 1 : ℚ) * M.card ≤ (q - 1) * (p - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (q * (p - 1) : ℚ) * 1 ≤ q * (p - 1) * O.card :=
      mul_le_mul_of_nonneg_left hO1' (mul_nonneg (by linarith) (by linarith))
    linarith
  have hOp : (0 : ℚ) < O.card * (p - 1) := mul_pos (by linarith) (by linarith)
  have hK : (0 : ℚ) < ((p * (q - 1) * M.card - (p - 1) * O.card) * q +
      (q * (p - 1) * O.card - (q - 1) * M.card)) * (O.card * (p - 1)) :=
    mul_pos (add_pos (mul_pos hU (by linarith)) hV) hOp
  have h1 := mul_pos hK (by linarith : 0 < X + Y)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hU.le i1
  have h3 := mul_nonpos_of_nonneg_of_nonpos hV.le i2
  refine absurd (add_nonpos h2 h3) (not_le.2 (h1.trans_eq ?_))
  ring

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
  obtain ⟨φ, h⟩ := exists_isPQ hp hqp hG hnc
  have hq1 := hq.two_le
  have hp2 : p ≠ 2 := by omega
  by_cases hline : ∃ H : Subgroup G, Nat.card H = q ∧ ∀ s ∈ S, φ s ≠ 1 → s ∈ H
  · obtain ⟨H, hH, hSH⟩ := hline
    -- a subgroup that contains `S` has order `p q`
    have hcard : ∀ K : Subgroup G, (∀ s ∈ S, s ∈ K) → Nat.card K = p * q := by
      intro K hK
      have h1 : K = ⊤ := top_le_iff.1 (hS ▸ (Subgroup.closure_le K).2 fun s hs => hK s hs)
      rw [h1, Subgroup.card_top, Nat.card_eq_fintype_card, hG]
    refine h.fair_of_line hp hp2 hq2 hturn S H hH hSH ?_ ?_
    · by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have h1 := hcard φ.ker fun s hs => MonoidHom.mem_ker.2 (hcon s hs)
      rw [h.card_ker] at h1
      nlinarith [hp.pos]
    · by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have h1 := hcard H fun s hs => by
        by_cases h2 : φ s = 1
        · rw [hcon s hs h2]; exact H.one_mem
        · exact hSH s hs h2
      rw [hH] at h1
      nlinarith [hq.pos, hp.two_le]
  · exact h.fair hp hp2 hq2 S hline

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
