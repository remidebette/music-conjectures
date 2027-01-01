module

public import MusicConjectures.Paths.FairOrderPQArc
public import MusicConjectures.Paths.IntervalDetours
public import MusicConjectures.Paths.RatioBricks
public import MusicConjectures.Paths.RatioOrder

/-!
# Fair traversals from two levels whose steps are in the ratio 1, 2, 3, 5 or 7

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Two levels whose steps are in a
good ratio") for the non-abelian groups `G` of order `p q`, `q < p` odd primes, with normal subgroup
`N` of order `p`. `FairOrderPQArc.lean` asks that `S` have one element of the subgroup of `c`, up to
inverse. Here it may have any others.

**Theorem** (`fair_order_pq_of_ratio`). If `S` generates `G` and has some `n` of order `p`, some `c`
of order `q`, and the element `c ^ j * n ^ κ * c ^ (-j)` or its inverse, with `κ` one of `1`, `2`,
`3`, `5`, `7`, other than `p`, and `j` not a multiple of `q`, then `mulCayley S` has a fair traversal.

**Theorem** (`fair_order_pq_of_power`). If some `g` in `G` and `ν` of order `p` have
`g * ν * g⁻¹` equal to `ν ^ 2`, `ν ^ 3`, `ν ^ 5`, `ν ^ 7` or the inverse of one of them, then
`mulCayley S` has a fair traversal for every `S` that generates `G`. In the affine group of `ℤ/p` this
says that `2`, `3`, `5` or `7` is a power of the multiplier `r`, up to sign.

Both are stated first for any `κ` such that the residues modulo `p` have an order whose steps are
`± 1` and `± κ` in turn (`fair_order_pq_of_order`, `fair_order_pq_of_power_order`), which is all that
the proof uses.

**Theorem** (`fair_order_pq_of_brick_power`). The same for every generating set when `κ ≥ 3` is odd,
`p = 2 κ m ± 1` and `κ` is a power of the multiplier up to sign: the order is that of
`RatioBricks.lean`.

Proof. `exists_ratio_order` orders `0, …, p - 1` by steps `± 1` and `± κ` in turn, by repeating a
block, for `κ` at most `3`; `RatioOrder.lean` orders `ℤ/p` in this way for `5` and `7`. This is
an order of `N` whose steps are seen as steps of `S` from the levels `1` and `y = c ^ j`.
By duality (`IsPQ.fair_of_ker_nonpos`) take a weighting `F` of the colours that is at most `0` along every Hamiltonian path; let `- T` be its total on `N`, and `F₁ ≥ F₂ ≥ …`
its `b` positive values on the line. The path of `IsPQ.exists_path_levels` along a walk from `1` to
`y` through the levels gives an inequality for each such walk.

* `b = 1`: the walk by one class `d` along the longer arc from `1` to `y`, as in
  `FairOrderPQArc.lean`.
* `2 b + 1 = q`: every element of the line but `1` is a step. The walk `1, g, g⁻¹, g², g⁻², …` with
  `g = y ^ 2` ends at `y` and has the steps `g, g ^ 2, …, g ^ (q - 1)` up to inverses, so it uses
  each class twice.
* `b ≥ 2` and `2 b + 3 ≤ q`: a walk by the classes of `F₁` and `F₂` through all the levels, or all but
  one, with at least two steps of the first (`IntervalDetours.exists_interval_path`).

In each case the total of `F` on the line is at most `T`.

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

/-- **Good ratios.** For a prime `p > 3` and `κ` one of `1`, `2`, `3`, `5`, `7`, other than `p`, the
residues modulo `p` have an order whose steps are `± 1` and `± κ` in turn. It is given by integers. -/
theorem exists_residue_order {p κ : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hκp : κ ≠ p)
    (hκ : κ = 1 ∨ κ = 2 ∨ κ = 3 ∨ κ = 5 ∨ κ = 7) :
    ∃ x : ℕ → ℤ, (∀ k < p, ∀ l < p, (x k : ZMod p) = x l → k = l) ∧
      (∀ k, k + 1 < p → k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k + 1 < p → k % 2 = 1 → x (k + 1) = x k + κ ∨ x k = x (k + 1) + κ := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hmod : ∀ r : ℕ, r.Prime → r ≠ p → p % r ≠ 0 := fun r hr hne h0 =>
    hne ((Nat.prime_dvd_prime_iff_eq hr hp).1 (Nat.dvd_of_mod_eq_zero h0))
  rcases (by omega : (κ = 1 ∨ κ = 2 ∨ κ = 3) ∨ κ = 5 ∨ κ = 7) with h | rfl | rfl
  · obtain ⟨x, hx, hinj, hx0, hx1⟩ :=
      exists_ratio_order hodd (hmod 3 Nat.prime_three (by omega)) h
    refine ⟨fun k => x k, fun k hk l hl hkl => hinj k hk l hl ?_, fun k _ hk => ?_, fun k _ hk => ?_⟩
    · rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff] at hkl
      exact Nat.ModEq.eq_of_lt_of_lt hkl (hx k hk) (hx l hl)
    · beta_reduce; exact_mod_cast hx0 k hk
    · beta_reduce; exact_mod_cast hx1 k hk
  · exact_mod_cast RatioOrder.exists_order_five (by omega) hodd (hmod 5 Nat.prime_five hκp)
  · exact_mod_cast RatioOrder.exists_order_seven hp3 (by rintro rfl; exact absurd hp (by decide)) hodd
      (hmod 7 (by decide) hκp)

/-- A prime `p > 3` that divides `κ ≤ 7` is `κ`. -/
theorem not_dvd_ratio {p κ : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hκp : κ ≠ p)
    (hκ : κ = 1 ∨ κ = 2 ∨ κ = 3 ∨ κ = 5 ∨ κ = 7) : ¬ p ∣ κ := fun h2 => by
  have h3 := Nat.le_of_dvd (by omega) h2
  have h4 : κ.Prime ∨ κ = 1 := by
    rcases hκ with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inr rfl | exact Or.inl (by decide)
  rcases h4 with h4 | h4
  · exact hκp ((Nat.prime_dvd_prime_iff_eq hp h4).1 h2).symm
  · omega

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
variable {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

omit [Fintype G] [DecidableEq G] hq in
/-- Two powers whose exponents differ by `d` differ by the `d`-th power, up to inverse. -/
theorem zpow_step (g : G) {a b : ℤ} {d : ℕ} (h : b = a + d ∨ a = b + d) :
    (g ^ a)⁻¹ * g ^ b = g ^ d ∨ (g ^ a)⁻¹ * g ^ b = (g ^ d)⁻¹ := by
  rcases h with rfl | rfl
  · left; rw [zpow_add, inv_mul_cancel_left, zpow_natCast]
  · right; rw [zpow_add, mul_inv_rev, inv_mul_cancel_right, zpow_natCast]

/-- Two levels, `1` and `y`, from which the steps of an order `u` of the kernel are seen in turn as
`n` and as `n'`, up to inverses. -/
structure TwoLevels (p : ℕ) (φ : G →* Multiplicative (ZMod q)) (Γ : Set G) (n n' y : G)
    (u : ℕ → G) : Prop where
  symm : ∀ g ∈ Γ, g⁻¹ ∈ Γ
  mem : n ∈ Γ
  map : φ n = 1
  ne_one : n ≠ 1
  mem' : n' ∈ Γ
  map' : φ n' = 1
  map_y : φ y ≠ 1
  map_u : ∀ k, φ (u k) = 1
  inj : ∀ k < p, ∀ l < p, u k = u l → k = l
  even : ∀ k, k + 1 < p → k % 2 = 0 →
    y⁻¹ * ((u k)⁻¹ * u (k + 1)) * y = n' ∨ y⁻¹ * ((u k)⁻¹ * u (k + 1)) * y = n'⁻¹
  odd : ∀ k, k + 1 < p → k % 2 = 1 → (u k)⁻¹ * u (k + 1) = n ∨ (u k)⁻¹ * u (k + 1) = n⁻¹

omit [DecidableEq G] in
/-- Every element of the line is a power of one of its elements outside the kernel. -/
theorem IsPQ.exists_pow_of_line (h : IsPQ p q φ) {H : Subgroup G} (hH : Nat.card H = q) {d y : G}
    (hdH : d ∈ H) (hd : φ d ≠ 1) (hyH : y ∈ H) : ∃ j < q, y = d ^ j := by
  have hd1 : d ≠ 1 := fun h1 => hd (by rw [h1, map_one])
  have h1 : y ∈ Subgroup.zpowers d := by rwa [zpowers_eq_of_prime_card hH hq.1 hdH hd1]
  have hord : orderOf d = q := orderOf_eq_prime (h.pow_eq_one hd) hd1
  have hfin : IsOfFinOrder d := orderOf_pos_iff.1 (hord ▸ hq.1.pos)
  obtain ⟨m, hm⟩ := (hfin.mem_powers_iff_mem_zpowers).2 h1
  exact ⟨m % q, Nat.mod_lt _ hq.1.pos, by rw [← hm, ← hord, pow_mod_orderOf]⟩

omit [DecidableEq G] in
/-- The two levels of a step `n` of the kernel and of `y * n ^ κ * y⁻¹`, when the residues modulo
`p` have an order whose steps are `± 1` and `± κ` in turn. -/
theorem IsPQ.exists_twoLevels (h : IsPQ p q φ) (hp : p.Prime) {S : Finset G} {n y : G}
    (hnΓ : n ∈ steps (S : Set G)) (hn : φ n = 1) (hy : φ y ≠ 1) {κ : ℕ}
    (hκ : ∃ x : ℕ → ℤ, (∀ k < p, ∀ l < p, (x k : ZMod p) = x l → k = l) ∧
      (∀ k, k + 1 < p → k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k + 1 < p → k % 2 = 1 → x (k + 1) = x k + κ ∨ x k = x (k + 1) + κ)
    (hκp : ¬ p ∣ κ)
    (hconj : y * n ^ κ * y⁻¹ ∈ S ∨ (y * n ^ κ * y⁻¹)⁻¹ ∈ S) :
    ∃ u, TwoLevels p φ (steps (S : Set G)) (y * n ^ κ * y⁻¹) n y u := by
  obtain ⟨x, hinj, hx0, hx1⟩ := hκ
  obtain ⟨g, hg⟩ : ∃ g, g = y * n * y⁻¹ := ⟨_, rfl⟩
  have hgκ : g ^ κ = y * n ^ κ * y⁻¹ := by rw [hg, conj_pow]
  have hφg : φ g = 1 := by rw [hg, map_mul, map_mul, hn, mul_one, map_inv, mul_inv_cancel]
  have hg1 : g ≠ 1 := by rw [hg, Ne, conj_eq_one_iff]; exact hnΓ.1
  have hord := h.orderOf_ker hp hφg hg1
  have hgκ1 : g ^ κ ≠ 1 := fun h1 => by
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at h2
    exact hκp h2
  have hback : y⁻¹ * g * y = n := by rw [hg]; group
  rw [← hgκ] at hconj ⊢
  refine ⟨fun k => g ^ x k, ⟨fun g hg => ⟨inv_ne_one.2 hg.1, by rw [inv_inv]; exact hg.2.symm⟩,
    ⟨hgκ1, hconj⟩, by rw [map_pow, hφg, one_pow], hgκ1, hnΓ, hn, hy,
    fun k => by rw [map_zpow, hφg, one_zpow],
    fun k hk l hl hkl => hinj k hk l hl ((ZMod.intCast_eq_intCast_iff _ _ _).2
      (by rw [← hord]; exact zpow_eq_zpow_iff_modEq.1 hkl)),
    fun k hk' hk => ?_, fun k hk' hk => zpow_step g (hx1 k hk' hk)⟩⟩
  rcases zpow_step g (d := 1) (by exact_mod_cast hx0 k hk' hk) with h1 | h1
  · left; simp only [h1, pow_one, hback]
  · right; simp only [h1, pow_one]; rw [← hback]; group

/-- **A path along two classes of the line.** It walks each coset of the line, or each but for one
place, by `d₁` and `d₂`, with at least two steps `d₁` in each. -/
theorem IsPQ.exists_path_two (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq5 : 5 ≤ q)
    {Γ : Set G} {n n' y : G} {u : ℕ → G} (hu : TwoLevels p φ Γ n n' y u) {H : Subgroup G}
    (hH : Nat.card H = q) (hyH : y ∈ H) {d₁ d₂ : G} (h1H : d₁ ∈ H) (h2H : d₂ ∈ H) (h1Γ : d₁ ∈ Γ)
    (h2Γ : d₂ ∈ Γ) (h1 : φ d₁ ≠ 1) (h2 : φ d₂ ≠ 1) (hne : d₂ ≠ d₁) (hne' : d₂ ≠ d₁⁻¹) :
    ∃ w α β e, IsCosetPath Γ ⊤ w ∧ α + β + e = q - 1 ∧ e ≤ 1 ∧ 2 ≤ α ∧
      ∀ x : Finset G, (∀ g, g⁻¹ ∈ x ↔ g ∈ x) →
        cnt x w (Fintype.card G - 1) = (p - 1) / 2 * (if n' ∈ x then 1 else 0) +
          ((p - 1) / 2 + e * (p - 1)) * (if n ∈ x then 1 else 0) +
            (p * α + e) * (if d₁ ∈ x then 1 else 0) + p * β * (if d₂ ∈ x then 1 else 0) := by
  have hodd : q % 2 = 1 := hq.1.eq_two_or_odd.resolve_left (by omega)
  -- up to inverses, `y = d ^ j` and `d₂ = d ^ i` with `q < 2 j` and `2 ≤ i`, `2 i < q`
  obtain ⟨d, hd, j, hj, hjq, hyj⟩ : ∃ d, (d = d₁ ∨ d = d₁⁻¹) ∧ ∃ j, q < 2 * j ∧ j < q ∧ y = d ^ j := by
    obtain ⟨j, hj, hyj⟩ := h.exists_pow_of_line hH h1H h1 hyH
    have hj0 : j ≠ 0 := by
      rintro rfl; exact hu.map_y (by rw [hyj, pow_zero, map_one])
    rcases lt_or_ge q (2 * j) with h3 | h3
    · exact ⟨d₁, Or.inl rfl, j, h3, hj, hyj⟩
    · refine ⟨d₁⁻¹, Or.inr rfl, q - j, by omega, by omega, ?_⟩
      rw [hyj, inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, show j + (q - j) = q by omega,
        h.pow_eq_one h1]
  have hdH : d ∈ H := by rcases hd with rfl | rfl <;> [exact h1H; exact H.inv_mem h1H]
  have hφd : φ d ≠ 1 := by rcases hd with rfl | rfl <;> [exact h1; rwa [map_inv, inv_ne_one]]
  have hdΓ : d ∈ Γ := by rcases hd with rfl | rfl <;> [exact h1Γ; exact hu.symm _ h1Γ]
  have hdq := h.pow_eq_one hφd
  obtain ⟨d', hd', i, hi, hiq, hdi⟩ : ∃ d', (d' = d₂ ∨ d' = d₂⁻¹) ∧
      ∃ i, 2 ≤ i ∧ 2 * i < q ∧ d' = d ^ i := by
    obtain ⟨i, hi, hyi⟩ := h.exists_pow_of_line hH hdH hφd h2H
    have hi0 : i ≠ 0 := by
      rintro rfl; exact h2 (by rw [hyi, pow_zero, map_one])
    have hi1 : i ≠ 1 := by
      rintro rfl
      rw [pow_one] at hyi
      rcases hd with rfl | rfl
      · exact hne hyi
      · exact hne' hyi
    have hi2 : i ≠ q - 1 := by
      rintro rfl
      have h3 : d₂ = d⁻¹ := by
        rw [hyi, eq_inv_iff_mul_eq_one, ← pow_succ, show q - 1 + 1 = q by omega, hdq]
      rcases hd with rfl | rfl
      · exact hne' h3
      · exact hne (by rw [h3, inv_inv])
    rcases lt_or_ge (2 * i) q with h3 | h3
    · exact ⟨d₂, Or.inl rfl, i, by omega, h3, hyi⟩
    · refine ⟨d₂⁻¹, Or.inr rfl, q - i, by omega, by omega, ?_⟩
      rw [hyi, inv_eq_iff_mul_eq_one, ← pow_add, show i + (q - i) = q by omega, hdq]
  have hd'Γ : d' ∈ Γ := by rcases hd' with rfl | rfl <;> [exact h2Γ; exact hu.symm _ h2Γ]
  -- the walk through the levels
  obtain ⟨e, he, M, hM, hMj, hMe⟩ : ∃ e ≤ 1, ∃ M, M + e = q - 1 ∧ j ≤ M ∧ (M - j) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (q - 1 - j) with h3 | h3
    · exact ⟨0, by omega, q - 1, by omega, by omega, h3⟩
    · exact ⟨1, le_rfl, q - 2, by omega, by omega, by omega⟩
  obtain ⟨t, ht0, htM, htle, htinj, htstep, htu⟩ :=
    IntervalDetours.exists_interval_path hi (by omega : i ≤ j + 1) hMj hMe
  obtain ⟨v, hv⟩ : ∃ v : ℕ → G, ∀ k, v k = d ^ j * (d ^ t (M - k))⁻¹ := ⟨_, fun _ => rfl⟩
  have hvM : v M = y := by rw [hv, Nat.sub_self, ht0, pow_zero, inv_one, mul_one, hyj]
  have hstep : ∀ k < M, (v k)⁻¹ * v (k + 1) = d ^ t (M - 1 - k + 1) * (d ^ t (M - 1 - k))⁻¹ := by
    intro k hk
    rw [hv, hv, show M - k = M - 1 - k + 1 by omega, show M - (k + 1) = M - 1 - k by omega]
    group
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Prop, ∀ k, U k ↔ t (k + 1) = t k + 1 ∨ t k = t (k + 1) + 1 :=
    ⟨_, fun _ => Iff.rfl⟩
  classical
  have hkind : ∀ k < M, ((v k)⁻¹ * v (k + 1) = (if U (M - 1 - k) then d else d') ∨
      (v k)⁻¹ * v (k + 1) = (if U (M - 1 - k) then d else d')⁻¹) := by
    intro k hk
    rw [hstep k hk]
    have hstep' := htstep (M - 1 - k) (by omega)
    unfold IntervalDetours.Step at hstep'
    have hup : ∀ a b, d ^ (a + b) * (d ^ a)⁻¹ = d ^ b := fun a b => by
      rw [Nat.add_comm, pow_add, mul_inv_cancel_right]
    have hdown : ∀ a b, d ^ a * (d ^ (a + b))⁻¹ = (d ^ b)⁻¹ := fun a b => by
      rw [Nat.add_comm, pow_add, mul_inv_rev, mul_inv_cancel_left]
    by_cases h3 : U (M - 1 - k)
    · rw [ite_eq_left h3]
      rcases (hU _).1 h3 with h4 | h4
      · left; rw [h4, hup, pow_one]
      · right; rw [h4, hdown, pow_one]
    · rw [ite_eq_right h3, hdi]
      rw [hU] at h3
      rcases hstep' with h4 | h4 | h4 | h4
      · exact absurd (Or.inl h4) h3
      · exact absurd (Or.inr h4) h3
      · left; rw [h4, hup]
      · right; rw [h4, hdown]
  have hvφ : ∀ k, φ (v k) * φ d ^ t (M - k) = φ d ^ j := fun k => by
    rw [hv, map_mul, map_inv, map_pow, map_pow, inv_mul_cancel_right]
  obtain ⟨w, hw, hcnt⟩ := h.exists_path_levels hp hp2 hu.map hu.ne_one hφd hu.mem
    (hu.symm _ hu.mem) hu.mem' (hu.symm _ hu.mem') hdΓ (b := M) (by omega) (v := v)
    (by rw [hv, Nat.sub_zero, htM, mul_inv_cancel])
    (fun k hk l hl hkl => by
      have h3 := hvφ k
      rw [hkl, ← hvφ l] at h3
      have h4 := htle (M - k) (by omega)
      have h5 := htle (M - l) (by omega)
      have h6 := pow_inj hφd (by omega) (by omega) (mul_left_cancel h3)
      have := htinj _ (by omega) _ (by omega) h6
      omega)
    (fun k hk s hs hks => by
      have h3 := hvφ k
      have h4 := htle (M - k) (by omega)
      obtain rfl : s = 0 := by omega
      rw [hks, hvM, hyj, map_pow, mul_assoc, ← pow_add, mul_eq_left] at h3
      have := pow_inj hφd (i := 0) (j := t (M - k) + 1) (by omega) (by omega)
        (by rw [pow_zero, ← h3, Nat.add_comm, Nat.zero_add])
      omega)
    (fun k hk => by
      have h3 : (if U (M - 1 - k) then d else d') ∈ Γ := by split_ifs <;> assumption
      rcases hkind k hk with h4 | h4 <;> rw [h4]
      · exact ⟨h3, hu.symm _ h3⟩
      · exact ⟨hu.symm _ h3, by rwa [inv_inv]⟩) hu.map_u hu.inj
    (by rw [hvM]; exact hu.even) hu.odd
  obtain ⟨α, hα⟩ : ∃ α, α = ∑ k ∈ range M, if U k then 1 else 0 := ⟨_, rfl⟩
  have hαM : α ≤ M := by
    rw [hα]
    refine (sum_le_card_nsmul _ _ 1 fun k _ => by split_ifs <;> simp).trans (by simp)
  have hjα : j ≤ α := by
    rw [hα]; simp only [hU]; exact htu
  refine ⟨w, α, M - α, e, hw, by omega, he, by omega, fun x hx => ?_⟩
  have hmem : ∀ g y' : G, g = y' ∨ g = y'⁻¹ → (g ∈ x ↔ y' ∈ x) := by
    rintro g y' (rfl | rfl)
    · rfl
    · exact hx y'
  rw [hcnt x hx, sum_congr rfl (g := fun k => (fun k => if U k then (if d₁ ∈ x then 1 else 0)
      else if d₂ ∈ x then 1 else 0) (M - 1 - k)) fun k hk => ?_,
    sum_range_reflect (fun k => if U k then (if d₁ ∈ x then 1 else 0) else if d₂ ∈ x then 1 else 0)]
  · have hsum : (∑ k ∈ range M, if U k then (if d₁ ∈ x then 1 else 0)
        else if d₂ ∈ x then 1 else 0) =
          α * (if d₁ ∈ x then 1 else 0) + (M - α) * (if d₂ ∈ x then 1 else 0) := by
      have h3 : ∀ A B : ℕ, (∑ k ∈ range M, if U k then A else B) + α * B = α * A + M * B := by
        intro A B
        rw [hα, sum_mul, sum_mul, ← sum_add_distrib]
        have h4 : M * B = ∑ k ∈ range M, B := by simp
        rw [h4, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by split_ifs <;> ring
      have h4 := h3 (if d₁ ∈ x then 1 else 0) (if d₂ ∈ x then 1 else 0)
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right (if d₂ ∈ x then 1 else 0) hαM
      omega
    rw [hsum, show q - 1 - M = e by omega]
    simp only [hmem d d₁ hd]
    ring
  · have h3 := hkind k (mem_range.1 hk)
    simp only [hmem _ _ h3]
    by_cases h4 : U (M - 1 - k)
    · simp only [ite_eq_left h4, hmem d d₁ hd]
    · simp only [ite_eq_right h4, hmem d' d₂ hd']

/-- **A path along every class of the line**, each used twice in each coset. -/
theorem IsPQ.exists_path_all (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {Γ : Set G} {n n' y : G} {u : ℕ → G} (hu : TwoLevels p φ Γ n n' y u)
    (hall : ∀ k, 0 < k → k < q → (y ^ 2) ^ k ∈ Γ) :
    ∃ w, IsCosetPath Γ ⊤ w ∧ ∀ x : Finset G, (∀ g, g⁻¹ ∈ x ↔ g ∈ x) →
      cnt x w (Fintype.card G - 1) = (p - 1) / 2 * (if n' ∈ x then 1 else 0) +
        (p - 1) / 2 * (if n ∈ x then 1 else 0) +
          p * ∑ k ∈ range (q - 1), if (y ^ 2) ^ (k + 1) ∈ x then 1 else 0 := by
  have hodd : q % 2 = 1 := hq.1.eq_two_or_odd.resolve_left hq2
  have hq1 := hq.1.two_le
  obtain ⟨g, hg⟩ : ∃ g, g = y ^ 2 := ⟨_, rfl⟩
  rw [← hg] at hall ⊢
  have hφg : φ g ≠ 1 := fun h1 => by
    rw [hg, map_pow] at h1
    have := pow_inj hu.map_y (i := 2) (j := 0) (by omega) hq.1.pos (by rw [h1, pow_zero])
    omega
  have hgq := h.pow_eq_one hφg
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ, ∀ k, E k =
      if k = 0 then 0 else if k % 2 = 0 then q - k / 2 else (k + 1) / 2 := ⟨_, fun _ => rfl⟩
  have hsame : ∀ a b, a = b + q → g ^ a = g ^ b := fun a b hab => by
    rw [hab, pow_add, hgq, mul_one]
  have hkind : ∀ k < q - 1, (g ^ E k)⁻¹ * g ^ E (k + 1) = g ^ (k + 1) ∨
      (g ^ E k)⁻¹ * g ^ E (k + 1) = (g ^ (k + 1))⁻¹ := by
    intro k hk
    rcases Nat.mod_two_eq_zero_or_one k with h1 | h1
    · left
      rw [inv_mul_eq_iff_eq_mul, ← pow_add]
      rcases Nat.eq_zero_or_pos k with rfl | h2
      · simp [hE]
      · refine (hsame _ _ ?_).symm
        rw [hE, hE, ite_eq_right (by omega), ite_eq_left h1, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        omega
    · right
      rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, ← pow_add]
      refine hsame _ _ ?_
      rw [hE, hE, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      omega
  have hlast : g ^ E (q - 1) = y := by
    rw [hE, ite_eq_right (by omega), ite_eq_left (by omega), hg, ← pow_mul,
      show 2 * (q - (q - 1) / 2) = q + 1 by omega, pow_succ, h.pow_eq_one hu.map_y, one_mul]
  obtain ⟨w, hw, hcnt⟩ := h.exists_path_levels hp hp2 hu.map hu.ne_one hφg hu.mem
    (hu.symm _ hu.mem) hu.mem' (hu.symm _ hu.mem')
    (by simpa using hall 1 one_pos (by omega)) (b := q - 1) (by omega) (v := fun k => g ^ E k)
    (by simp [hE])
    (fun k hk l hl hkl => by
      rw [map_pow, map_pow] at hkl
      have h1 := pow_inj hφg (by rw [hE]; split_ifs <;> omega) (by rw [hE]; split_ifs <;> omega) hkl
      rw [hE, hE] at h1
      split_ifs at h1 <;> omega)
    (fun k hk t ht => by omega)
    (fun k hk => by
      have h1 := hall (k + 1) (by omega) (by omega)
      rcases hkind k hk with h2 | h2 <;> rw [h2]
      · exact ⟨h1, hu.symm _ h1⟩
      · exact ⟨hu.symm _ h1, by rwa [inv_inv]⟩) hu.map_u hu.inj
    (by rw [hlast]; exact hu.even) hu.odd
  refine ⟨w, hw, fun x hx => ?_⟩
  rw [hcnt x hx, Nat.sub_self, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  congr 2
  refine sum_congr rfl fun k hk => ?_
  rcases hkind k (mem_range.1 hk) with h2 | h2
  · simp only [h2]
  · simp only [h2, hx]

/-- **The mixture.** All the elements of `S` outside the kernel lie in one subgroup `H` of order `q`,
and two levels `1` and `y` of `H` see the steps of an order of the kernel as steps of `S`. Then
`mulCayley S` has a fair traversal. -/
theorem IsPQ.fair_of_two_levels (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (S : Finset G) (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, φ s ≠ 1 → s ∈ H)
    (hout : ∃ s ∈ S, φ s ≠ 1) {n n' y : G} {u : ℕ → G}
    (hu : TwoLevels p φ (steps (S : Set G)) n n' y u) (hyH : y ∈ H) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hin : ∃ s ∈ S, φ s = 1 ∧ s ≠ 1 := by
    rcases hu.mem.2 with h1 | h1
    · exact ⟨n, h1, hu.map, hu.ne_one⟩
    · exact ⟨n⁻¹, h1, by rw [map_inv, hu.map, inv_one], inv_ne_one.2 hu.ne_one⟩
  refine h.fair_of_ker_nonpos hp hp2 hq2 S hout hin fun F hno hneg hY => ?_
  have hself : ∀ g : G, g ∈ ({g, g⁻¹} : Finset G) := fun g => mem_insert_self _ _
  have hsingle : ∀ g ∈ steps (S : Set G), φ g = 1 → ∑ m ∈ kerColours φ S, F m ≤ F {g, g⁻¹} := by
    intro g hg hg1
    have hm : ({g, g⁻¹} : Finset G) ∈ kerColours φ S :=
      mem_filter.2 ⟨pair_mem_colours hg, fun h1 => h1 g (hself g) hg1⟩
    rw [← add_sum_erase _ _ hm]
    have := sum_nonpos fun m' (hm' : m' ∈ (kerColours φ S).erase {g, g⁻¹}) =>
      hneg m' (mem_of_mem_erase hm')
    linarith
  have hX := sum_nonpos hneg
  have hn := hsingle n hu.mem hu.map
  have hn' := hsingle n' hu.mem' hu.map'
  set X := ∑ m ∈ kerColours φ S, F m
  have hOS : outColours φ S ⊆ colours S := outColours_subset
  -- a colour of the line is the pair of a step of `S` in `H`
  have hrep : ∀ x ∈ outColours φ S, ∃ d, d ∈ steps (S : Set G) ∧ d ∈ H ∧ φ d ≠ 1 ∧
      x = {d, d⁻¹} := by
    intro x hx
    obtain ⟨d, hdS, hd1, rfl⟩ := mem_colours.1 (hOS hx)
    have hd := map_ne_one_of_mem hx (hself d)
    exact ⟨d, ⟨hd1, Or.inl hdS⟩, hSH d hdS hd, hd, rfl⟩
  have hcard := h.two_mul_card_outColours hp hp2 hq2 S H hH hSH
  -- the positive values
  obtain ⟨B, hB⟩ : ∃ B, B = (outColours φ S).filter fun x => 0 < F x := ⟨_, rfl⟩
  have hBO : B ⊆ outColours φ S := hB ▸ filter_subset _ _
  have hBpos : ∀ x ∈ B, 0 < F x := fun x hx => by rw [hB] at hx; exact (mem_filter.1 hx).2
  have hYB : ∑ x ∈ outColours φ S, F x ≤ ∑ x ∈ B, F x := by
    rw [hB, ← sum_filter_add_sum_filter_not (outColours φ S) fun x => 0 < F x]
    have := sum_nonpos fun x (hx : x ∈ (outColours φ S).filter fun x => ¬ 0 < F x) =>
      not_lt.1 (mem_filter.1 hx).2
    linarith
  suffices hmain : X + ∑ x ∈ B, F x ≤ 0 by linarith
  have hBne : B.Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty] at h1
    rw [h1, sum_empty] at hYB
    linarith
  have hBcard := card_le_card hBO
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 :=
    ⟨p / 2, by have := hp.eq_two_or_odd.resolve_left hp2; omega⟩
  have hpm : (p : ℚ) = 2 * m + 1 := by exact_mod_cast hm
  have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  obtain ⟨x₁, hx₁, hmax₁⟩ := exists_max_image B F hBne
  obtain ⟨d₁, h1Γ, h1H, h1, rfl⟩ := hrep _ (hBO hx₁)
  have hF1 := hBpos _ hx₁
  by_cases hB1 : B.card = 1
  · -- one positive value
    obtain ⟨x, hx⟩ := card_eq_one.1 hB1
    rw [hx, mem_singleton] at hx₁
    rw [hx, sum_singleton, ← hx₁]
    obtain ⟨j, hj, hyj⟩ := h.exists_pow_of_line hH h1H h1 hyH
    have hj0 : j ≠ 0 := by
      rintro rfl; exact hu.map_y (by rw [hyj, pow_zero, map_one])
    have hodd : q % 2 = 1 := hq.1.eq_two_or_odd.resolve_left hq2
    rcases lt_or_ge q (2 * j) with h3 | h3
    · exact h.arc_nonpos hp hp2 S h1Γ h1 hu.mem hu.map hu.mem' hu.map' hj h3 hu.map_u hu.inj
        (by rw [← hyj]; exact hu.even) hu.odd hno hneg
    · have hyj' : y = d₁⁻¹ ^ (q - j) := by
        rw [hyj, inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, show j + (q - j) = q by omega,
          h.pow_eq_one h1]
      have := h.arc_nonpos hp hp2 S (hu.symm _ h1Γ) (by rwa [map_inv, inv_ne_one]) hu.mem hu.map
        hu.mem' hu.map' (b := q - j) (by omega) (by omega) hu.map_u hu.inj
        (by rw [← hyj']; exact hu.even) hu.odd hno hneg
      rwa [inv_inv, pair_comm] at this
  have hB2 : 2 ≤ B.card := by have := card_pos.2 hBne; omega
  by_cases hBq : 2 * B.card + 1 = q
  · -- every class of the line is there, with a positive value
    have hBeq : B = outColours φ S := eq_of_subset_of_card_le hBO (by omega)
    obtain ⟨g, hg⟩ : ∃ g, g = y ^ 2 := ⟨_, rfl⟩
    have hgH : g ∈ H := hg ▸ H.pow_mem hyH 2
    have hφg : φ g ≠ 1 := fun h1 => by
      rw [hg, map_pow] at h1
      have := pow_inj hu.map_y (i := 2) (j := 0) (by omega) hq.1.pos (by rw [h1, pow_zero])
      omega
    have hcol : ∀ k, 0 < k → k < q → ({g ^ k, (g ^ k)⁻¹} : Finset G) ∈ B := by
      intro k hk hkq
      by_contra hno'
      have hφk : φ (g ^ k) ≠ 1 := fun h1 => by
        rw [map_pow] at h1
        have := pow_inj hφg (i := k) (j := 0) hkq hq.1.pos (by rw [h1, pow_zero])
        omega
      have hk1 : g ^ k ≠ 1 := fun h1 => hφk (by rw [h1, map_one])
      have hBS := hBO.trans hOS
      have h3 := two_mul_card_colours h hp hp2 hq2 hBS H (fun x hx z hz => by
          obtain ⟨d, -, hdH, -, rfl⟩ := hrep _ (hBO hx)
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hdH
          · exact H.inv_mem hdH) {1, g ^ k, (g ^ k)⁻¹}
        (fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact H.one_mem
          · exact H.pow_mem hgH k
          · exact H.inv_mem (H.pow_mem hgH k))
        (fun x hx z hz hz' => by
          have hxS := hBS hx
          simp only [mem_insert, mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · exact one_notMem_colour hxS hz
          · exact hno' (colour_eq hxS hz ▸ hx)
          · exact hno' (colour_eq hxS ((inv_mem_colour hxS).1 hz) ▸ hx))
      rw [hH, card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hk1.symm, (inv_ne_one.2 hk1).symm⟩),
        card_pair (h.ne_inv hp hp2 hq2 hk1)] at h3
      omega
    have hstepg : ∀ k, 0 < k → k < q → g ^ k ∈ steps (S : Set G) := fun k hk hkq =>
      mem_steps_of_mem_colour (hOS (hBO (hcol k hk hkq))) (hself _)
    obtain ⟨w, hw, hcnt⟩ := h.exists_path_all hp hp2 hq2 hu (by rw [← hg]; exact hstepg)
    rw [← hg] at hcnt
    have h3 := hno w hw
    have h4 : ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x =
        m * F {n', n'⁻¹} + m * F {n, n⁻¹} +
          p * ∑ k ∈ range (q - 1), F {g ^ (k + 1), (g ^ (k + 1))⁻¹} := by
      rw [← sum_colours_mem S F (pair_mem_colours hu.mem),
        ← sum_colours_mem S F (pair_mem_colours hu.mem'),
        sum_congr rfl fun k hk => (sum_colours_mem S F (pair_mem_colours (hstepg (k + 1)
          (by omega) (by have := mem_range.1 hk; omega)))).symm, sum_comm, mul_sum, mul_sum,
        mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [hcnt x fun g => inv_mem_colour hx, ← sum_mul, show (p - 1) / 2 = m by omega]
      push_cast
      ring
    rw [h4] at h3
    have h5 : ∑ x ∈ B, F x ≤ ∑ k ∈ range (q - 1), F {g ^ (k + 1), (g ^ (k + 1))⁻¹} := by
      rw [← sum_fiberwise_of_maps_to (s := range (q - 1)) (t := B)
        (g := fun k : ℕ => ({g ^ (k + 1), (g ^ (k + 1))⁻¹} : Finset G))
        (fun k hk => hcol _ (by omega) (by have := mem_range.1 hk; omega))
        fun k => F {g ^ (k + 1), (g ^ (k + 1))⁻¹}]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨d, -, hdH, hd, rfl⟩ := hrep _ (hBO hx)
      obtain ⟨k, hk, hdk⟩ := h.exists_pow_of_line hH hgH hφg hdH
      have hk0 : k ≠ 0 := by
        rintro rfl; exact hd (by rw [hdk, pow_zero, map_one])
      have hk' : k - 1 + 1 = k := by omega
      refine (single_le_sum (f := fun k => F {g ^ (k + 1), (g ^ (k + 1))⁻¹}) (fun k' hk' => ?_)
        (mem_filter.2 ⟨mem_range.2 (by omega : k - 1 < q - 1), by simp only [hk', ← hdk]⟩)).trans'
          (by simp only [hk', ← hdk]; exact le_rfl)
      simp only [(mem_filter.1 hk').2]
      exact (hBpos _ hx).le
    have h6 := mul_le_mul_of_nonneg_left hn hm0
    have h7 := mul_le_mul_of_nonneg_left hn' hm0
    have h8 := mul_le_mul_of_nonneg_left h5 hp0.le
    refine nonpos_of_mul_nonpos_right (a := (p : ℚ)) ?_ hp0
    rw [mul_add]
    have h9 : (p : ℚ) * X = m * X + m * X + X := by rw [hpm]; ring
    linarith
  · -- the two largest values
    obtain ⟨x₂, hx₂, hmax₂⟩ := exists_max_image (B.erase {d₁, d₁⁻¹}) F
      (card_pos.1 (by rw [card_erase_of_mem hx₁]; omega))
    obtain ⟨hx12, hx₂B⟩ := mem_erase.1 hx₂
    obtain ⟨d₂, h2Γ, h2H, h2, rfl⟩ := hrep _ (hBO hx₂B)
    have hF2 := hBpos _ hx₂B
    have h12 := hmax₁ _ hx₂B
    obtain ⟨w, α, β, e, hw, hsum, he, hα, hcnt⟩ := h.exists_path_two hp hp2 (by omega) hu hH hyH h1H
      h2H h1Γ h2Γ h1 h2 (fun h3 => hx12 (by rw [h3])) fun h3 => hx12 (by
        rw [h3, inv_inv, pair_comm])
    have h3 := hno w hw
    have h4 : ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x =
        m * F {n', n'⁻¹} + (m + e * (2 * m)) * F {n, n⁻¹} + (p * α + e) * F {d₁, d₁⁻¹} +
          p * β * F {d₂, d₂⁻¹} := by
      rw [← sum_colours_mem S F (pair_mem_colours hu.mem),
        ← sum_colours_mem S F (pair_mem_colours hu.mem'),
        ← sum_colours_mem S F (pair_mem_colours h1Γ), ← sum_colours_mem S F (pair_mem_colours h2Γ),
        mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [hcnt x fun g => inv_mem_colour hx, show (p - 1) / 2 = m by omega,
        show p - 1 = 2 * m by omega]
      push_cast
      ring
    rw [h4] at h3
    -- the total is at most `F₁ + (b - 1) F₂`
    have h5 : ∑ x ∈ B, F x ≤ F {d₁, d₁⁻¹} + (B.card - 1) * F {d₂, d₂⁻¹} := by
      rw [← add_sum_erase _ _ hx₁]
      have := sum_le_card_nsmul _ _ _ hmax₂
      rw [card_erase_of_mem hx₁, nsmul_eq_mul, Nat.cast_pred (by omega)] at this
      linarith
    have he0 : (0 : ℚ) ≤ e := Nat.cast_nonneg e
    have h6 := mul_le_mul_of_nonneg_left hn (add_nonneg hm0 (mul_nonneg he0
      (mul_nonneg zero_le_two hm0)))
    have h7 := mul_le_mul_of_nonneg_left hn' hm0
    have h8 : (p : ℚ) * ((1 + e) * X + α * F {d₁, d₁⁻¹} + β * F {d₂, d₂⁻¹}) ≤ 0 := by
      have h9 : (0 : ℚ) ≤ e * F {d₁, d₁⁻¹} := mul_nonneg he0 hF1.le
      have h10 : (1 + e : ℚ) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hX
      have h11 : (p : ℚ) * ((1 + e) * X) =
          m * X + (m + e * (2 * m)) * X + (1 + e) * X := by rw [hpm]; ring
      rw [mul_add, mul_add, h11]
      linarith
    have h9 := nonpos_of_mul_nonpos_right h8 hp0
    have hsum' : (α : ℚ) + β + e = q - 1 := by
      have := hq.1.pos
      rw [← Nat.cast_pred this, ← hsum]; push_cast; ring
    have hα' : (2 : ℚ) ≤ α := by exact_mod_cast hα
    have hbq : 2 * (B.card : ℚ) + 3 ≤ q := by
      have hodd : q % 2 = 1 := hq.1.eq_two_or_odd.resolve_left hq2
      exact_mod_cast (by omega : 2 * B.card + 3 ≤ q)
    have hb2 : (2 : ℚ) ≤ B.card := by exact_mod_cast hB2
    have h10 : (1 + e : ℚ) * (F {d₁, d₁⁻¹} + (B.card - 1) * F {d₂, d₂⁻¹}) ≤
        α * F {d₁, d₁⁻¹} + β * F {d₂, d₂⁻¹} := by
      have h11 : (0 : ℚ) ≤ (α - (1 + e)) * (F {d₁, d₁⁻¹} - F {d₂, d₂⁻¹}) := by
        refine mul_nonneg ?_ (sub_nonneg.2 h12)
        have : (e : ℚ) ≤ 1 := by exact_mod_cast he
        linarith
      have h12 : (0 : ℚ) ≤ (α + β - (1 + e) * B.card) * F {d₂, d₂⁻¹} := by
        refine mul_nonneg ?_ hF2.le
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
        · push_cast at *; linarith
        · push_cast at *; linarith
      linarith
    have h11 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℚ) ≤ 1 + e)
    refine nonpos_of_mul_nonpos_right (a := (1 + e : ℚ)) ?_ (by linarith)
    linarith

/-- **Two steps of order `p` seen from two levels, for a ratio with an order.** Let `G` be a
non-abelian group of order `p q`, with `q < p` primes and `q ≠ 2`, and `S` a set that generates `G`.
Suppose that `S` has an element `n` of order `p`, an element `c` of order `q`, and
`c ^ j * n ^ κ * (c ^ j)⁻¹` or its inverse, with `j` not a multiple of `q` and `κ` not a multiple of
`p`, and that the residues modulo `p` have an order whose steps are `± 1` and `± κ` in turn. Then
`mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same positive number of
times. -/
theorem fair_order_pq_of_order {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    {n c : G} (hnS : n ∈ S) (hn : orderOf n = p) (hcS : c ∈ S) (hc : orderOf c = q)
    {j κ : ℕ} (hj : ¬ q ∣ j)
    (hκ : ∃ x : ℕ → ℤ, (∀ k < p, ∀ l < p, (x k : ZMod p) = x l → k = l) ∧
      (∀ k, k + 1 < p → k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k + 1 < p → k % 2 = 1 → x (k + 1) = x k + κ ∨ x k = x (k + 1) + κ)
    (hκp : ¬ p ∣ κ) (hconj : c ^ j * n ^ κ * (c ^ j)⁻¹ ∈ S ∨ (c ^ j * n ^ κ * (c ^ j)⁻¹)⁻¹ ∈ S) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  refine fair_order_pq_of_line hp hq hqp hq2 hG hnc S hS fun φ h H hH hSH hout _ => ?_
  have hφ : ∀ g : G, orderOf g = p → φ g = 1 := fun g hg => by
    by_contra h1
    have h2 := orderOf_dvd_of_pow_eq_one (h.pow_eq_one h1)
    rw [hg] at h2
    exact absurd (Nat.le_of_dvd hq.pos h2) (by omega)
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hn
    exact hp.one_lt.ne hn
  have hφc : φ c ≠ 1 := fun h1 => by
    have h2 := h.orderOf_ker hp h1 (by rintro rfl; rw [orderOf_one] at hc; omega)
    omega
  have hφy : φ (c ^ j) ≠ 1 := fun h1 => hj (by
    rw [map_pow] at h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rwa [orderOf_residue hφc] at h2)
  obtain ⟨u, hu⟩ := h.exists_twoLevels hp (S := S) ⟨hn1, Or.inl hnS⟩ (hφ n hn) hφy hκ hκp hconj
  exact h.fair_of_two_levels hp (by omega) hq2 S H hH hSH hout hu (H.pow_mem (hSH c hcS hφc) j)

/-- **Two steps of order `p` in a good ratio, seen from two levels.** Let `G` be a non-abelian group
of order `p q`, with `q < p` primes and `q ≠ 2`, and `S` a set that generates `G`. Suppose that `S`
has an element `n` of order `p`, an element `c` of order `q`, and `c ^ j * n ^ κ * (c ^ j)⁻¹` or its
inverse, with `κ` one of `1`, `2`, `3`, `5`, `7`, other than `p`, and `j` not a multiple of `q`. Then
`mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same positive number of
times.

With `κ = 1`: a step of order `p` together with any other conjugate of it by a power of `c`
(`fair_order_pq_of_conj_pow` without its last hypothesis). -/
theorem fair_order_pq_of_ratio {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    {n c : G} (hnS : n ∈ S) (hn : orderOf n = p) (hcS : c ∈ S) (hc : orderOf c = q)
    {j κ : ℕ} (hj : ¬ q ∣ j) (hκ : κ = 1 ∨ κ = 2 ∨ κ = 3 ∨ κ = 5 ∨ κ = 7)
    (hκp : κ ≠ p) (hconj : c ^ j * n ^ κ * (c ^ j)⁻¹ ∈ S ∨ (c ^ j * n ^ κ * (c ^ j)⁻¹)⁻¹ ∈ S) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hp3 : 3 < p := by
    have h2 := hq.two_le
    omega
  exact fair_order_pq_of_order hp hq hqp hq2 hG hnc S hS hnS hn hcS hc hj
    (exists_residue_order hp hp3 hκp hκ) (not_dvd_ratio hp hp3 hκp hκ) hconj

/-- **When a ratio with an order is a power of the multiplier, up to sign, every generating set.**
Let `G` be a non-abelian group of order `p q`, with `q < p` primes and `q ≠ 2`, in which some
conjugate `g * ν * g⁻¹` of an element `ν` of order `p` is `ν ^ κ` or its inverse, where `p` divides
neither `κ - 1` nor `κ + 1` and the residues modulo `p` have an order whose steps are `± 1` and `± κ`
in turn. Then for every set `S` that generates `G`, `mulCayley S` has a nonempty list of Hamiltonian
paths that use every edge the same positive number of times. The pairs `S = {n, c}` are included. -/
theorem fair_order_pq_of_power_order {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) {g ν : G} (hν : orderOf ν = p) {κ : ℕ}
    (hκ : ∃ x : ℕ → ℤ, (∀ k < p, ∀ l < p, (x k : ZMod p) = x l → k = l) ∧
      (∀ k, k + 1 < p → k % 2 = 0 → x (k + 1) = x k + 1 ∨ x k = x (k + 1) + 1) ∧
        ∀ k, k + 1 < p → k % 2 = 1 → x (k + 1) = x k + κ ∨ x k = x (k + 1) + κ)
    (hκ1 : ¬ p ∣ κ - 1) (hκ2 : ¬ p ∣ κ + 1)
    (hpow : g * ν * g⁻¹ = ν ^ κ ∨ g * ν * g⁻¹ = (ν ^ κ)⁻¹)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  refine fair_order_pq_of_line hp hq hqp hq2 hG hnc S hS fun φ h H hH hSH hout hin => ?_
  obtain ⟨c, hcS, hc⟩ := id hout
  obtain ⟨n, hnS, hn, hn1⟩ := hin
  have hν1 : ν ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hν
    exact hp.one_lt.ne hν
  have hκp : ¬ p ∣ κ := fun h1 => by
    have h2 : orderOf ν ∣ κ := by rw [hν]; exact h1
    rw [orderOf_dvd_iff_pow_eq_one.1 h2, inv_one, or_self, conj_eq_one_iff] at hpow
    exact hν1 hpow
  have hκ0 : 0 < κ := Nat.pos_of_ne_zero (by rintro rfl; exact hκp (dvd_zero p))
  have hφν : φ ν = 1 := by
    by_contra h1
    have h2 := orderOf_dvd_of_pow_eq_one (h.pow_eq_one h1)
    rw [hν] at h2
    exact absurd (Nat.le_of_dvd hq.pos h2) (by omega)
  -- the elements of the kernel are the powers of `ν`
  have hker : ∀ x, φ x = 1 → ∃ a : ℤ, ν ^ a = x := fun x hx => by
    rw [← Subgroup.mem_zpowers_iff, zpowers_eq_ker h.card_ker hp hφν hν1]; exact hx
  have hcomm : ∀ x z, φ x = 1 → φ z = 1 → x * z = z * x := fun x z hx hz => by
    obtain ⟨a, rfl⟩ := hker x hx
    obtain ⟨b, rfl⟩ := hker z hz
    exact (Commute.zpow_zpow_self ν a b).eq
  have hgn : g * n * g⁻¹ = n ^ κ ∨ g * n * g⁻¹ = (n ^ κ)⁻¹ := by
    obtain ⟨a, rfl⟩ := hker n hn
    rw [← conj_zpow]
    refine hpow.imp (fun h1 => ?_) fun h1 => ?_ <;> rw [h1]
    · rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    · rw [inv_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  -- `g` is not in the kernel
  have hφg : φ g ≠ 1 := fun h1 => by
    rw [hcomm g n h1 hn, mul_inv_cancel_right] at hgn
    have hord := h.orderOf_ker hp hn hn1
    have h2 : orderOf n ∣ κ - 1 ∨ orderOf n ∣ κ + 1 := by
      rcases hgn with h2 | h2
      · left
        rw [orderOf_dvd_iff_pow_eq_one, ← mul_right_inj n, ← pow_succ',
          show κ - 1 + 1 = κ by omega, ← h2, mul_one]
      · right
        rw [orderOf_dvd_iff_pow_eq_one, pow_succ, ← eq_inv_iff_mul_eq_one, ← inv_eq_iff_eq_inv]
        exact h2.symm
    rw [hord] at h2
    exact h2.elim hκ1 hκ2
  -- a power of `c` acts on the kernel as `g`
  obtain ⟨j, -, hj⟩ := exists_pow_eq hc (φ g)
  have hcj : c ^ j * n * (c ^ j)⁻¹ = g * n * g⁻¹ := by
    have h1 : φ (g⁻¹ * c ^ j) = 1 := by rw [map_mul, map_inv, map_pow, hj, inv_mul_cancel]
    have h2 := hcomm _ _ h1 hn
    calc _ = g * (g⁻¹ * c ^ j * n) * (c ^ j)⁻¹ := by group
      _ = g * n * g⁻¹ := by rw [h2]; group
  have hy : φ (c ^ j)⁻¹ ≠ 1 := by rwa [map_inv, inv_ne_one, map_pow, hj]
  obtain ⟨u, hu⟩ := h.exists_twoLevels hp (S := S) (y := (c ^ j)⁻¹) ⟨hn1, Or.inl hnS⟩ hn hy
    hκ hκp (by
      rw [← hcj] at hgn
      rcases hgn with h1 | h1
      · left; rw [← h1]; convert hnS using 1; group
      · right
        rw [show n ^ κ = (c ^ j * n * (c ^ j)⁻¹)⁻¹ by rw [h1, inv_inv]]; convert hnS using 1; group)
  exact h.fair_of_two_levels hp (by omega) hq2 S H hH hSH hout hu
    (H.inv_mem (H.pow_mem (hSH c hcS hc) j))

/-- **When `2`, `3`, `5` or `7` is a power of the multiplier, up to sign, every generating set.** Let `G`
be a non-abelian group of order `p q`, with `q < p` primes and `q ≠ 2`, in which some conjugate
`g * ν * g⁻¹` of an element `ν` of order `p` is `ν ^ 2`, `ν ^ 3`, `ν ^ 5`, `ν ^ 7` or the inverse of
one of them. Then for every set `S` that generates `G`, `mulCayley S` has a nonempty list of
Hamiltonian paths that use every edge the same positive number of times. The pairs
`S = {n, c}` are included. -/
theorem fair_order_pq_of_power {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) {g ν : G} (hν : orderOf ν = p) {κ : ℕ}
    (hκ : κ = 2 ∨ κ = 3 ∨ κ = 5 ∨ κ = 7)
    (hpow : g * ν * g⁻¹ = ν ^ κ ∨ g * ν * g⁻¹ = (ν ^ κ)⁻¹)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  have hp3 : 3 < p := by omega
  have hν1 : ν ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hν
    exact hp.one_lt.ne hν
  have hκp : κ ≠ p := by
    rintro rfl
    rw [← hν, pow_orderOf_eq_one, inv_one, or_self, conj_eq_one_iff] at hpow
    exact hν1 hpow
  refine fair_order_pq_of_power_order hp hq hqp hq2 hG hnc hν
    (exists_residue_order hp hp3 hκp (Or.inr hκ)) (fun h2 => ?_) (fun h2 => ?_) hpow S hS
  all_goals
    have h3 := Nat.le_of_dvd (by omega) h2
    have h4 : p ≤ 8 := by omega
    rcases hκ with rfl | rfl | rfl | rfl <;> interval_cases p <;> revert hp h2 <;> decide

/-- **Bricks: when an odd `κ ≥ 3` with `p = 2 κ m ± 1` is a power of the multiplier, up to sign,
every generating set.** Let `G` be a non-abelian group of order `p q`, with `q < p` primes and
`q ≠ 2`, in which some conjugate `g * ν * g⁻¹` of an element `ν` of order `p` is `ν ^ κ` or its
inverse, with `κ ≥ 3` odd and `p = 2 κ m + 1` or `p = 2 κ m - 1`. Then for every set `S` that
generates `G`, `mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the same
positive number of times. The order of `ℤ/p` is that of `RatioBricks.lean`. -/
theorem fair_order_pq_of_brick_power {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) {g ν : G} (hν : orderOf ν = p) {κ m : ℕ}
    (hκ : κ % 2 = 1) (hκ3 : 3 ≤ κ) (hm : p = 2 * κ * m + 1 ∨ p + 1 = 2 * κ * m)
    (hpow : g * ν * g⁻¹ = ν ^ κ ∨ g * ν * g⁻¹ = (ν ^ κ)⁻¹)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hm1 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have h2 := hp.two_le
      omega
    · exact h
  have h1 : 2 * κ * 1 ≤ 2 * κ * m := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm1)
  refine fair_order_pq_of_power_order hp hq hqp hq2 hG hnc hν
    (RatioOrder.exists_order_of_bricks hκ hm) (fun h2 => ?_) (fun h2 => ?_) hpow S hS
  all_goals
    have h3 := Nat.le_of_dvd (by omega) h2
    omega

end FairOrderPQ
