module

public import MusicConjectures.Paths.FairOrderPQConj

/-!
# Fair traversals from two levels of the line

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "Two levels whose steps are in a
good ratio") for the non-abelian groups `G` of order `p q`, `q < p` odd primes, with normal subgroup
`N` of order `p`, when `S` has only one element `c` outside `N`, up to inverse.

**Theorem** (`fair_order_pq_of_conj_pow`). If `S` generates `G` and has some `n` of order `p`, some
`c` of order `q`, a conjugate `c ^ j * n * c ^ (-j)` with `j` not a multiple of `q`, or the inverse
of that conjugate, and no other element than `1`, `c`, `c⁻¹` in the subgroup of `c`, then
`mulCayley S` has a fair traversal. The case `j = 1` is `fair_order_pq_of_conj`.

Proof. Write the elements `u * c ^ i` with `u` in `N` and `0 ≤ i < q`; the *level* is `i`. Let `b`
be at least `(q + 1) / 2` and `u 0, …, u (p - 1)` the elements of `N` in an order whose steps are
seen in turn as `n'` from the level `b` and as `n` from the level `0`, up to inverses. The path
(`IsPQ.exists_path_arc`) walks the levels `0, …, b` of the first coset of `⟨c⟩`, steps by `n'`,
walks back the levels `b, …, 0` of the second coset, steps by `n`, and so on. As `p` is odd it ends
at the level `b`, and the levels `b + 1, …, q - 1` that are left are each walked whole by `n`, with
a step `c` before each. It has `(q - b) (p - 1)` steps in `N` and `p b + (q - 1 - b)` steps `c`, at
least as many. This is enough (`IsPQ.fair_of_arc`), by the mixture with the paths that walk the
cosets of `N` (`IsPQ.fair_of_ker_nonpos`). For a conjugate the order is `n ^ 0, n ^ 1, …`.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}

section Arc

variable {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

/-- The sum over `K` rows of `p` terms, each row beginning with `A` and followed by terms `C`. -/
private theorem sum_rows_head {s : ℕ → ℕ} {p A C : ℕ} (hp : 0 < p) (K : ℕ)
    (hs : ∀ i, s i = if i % p = 0 then A else C) :
    ∑ i ∈ range (K * p), s i = K * A + K * (p - 1) * C := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ', hs, (div_mod_add (by omega)).2,
      sum_congr rfl (g := fun _ => C) fun j hj => by
        rw [hs, (div_mod_add (by have := mem_range.1 hj; omega)).2]; simp]
    simp only [sum_const, card_range, smul_eq_mul, Nat.add_sub_cancel, ite_true]
    ring

/-- The sum over `K` rows of `b + 1` terms, whose first `b` terms have the sum `C`, and whose last
terms are `A` and `B` in turn. -/
private theorem sum_rows_total {s : ℕ → ℕ} {b A B C : ℕ} (K : ℕ)
    (hC : ∀ k < K, ∑ j ∈ range b, s (k * (b + 1) + j) = C)
    (hAB : ∀ k < K, s (k * (b + 1) + b) = if k % 2 = 0 then A else B) :
    ∑ i ∈ range (K * (b + 1)), s i = K * C + (K + 1) / 2 * A + K / 2 * B := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, sum_range_add, ih (fun k hk => hC k (by omega)) fun k hk => hAB k (by omega),
      sum_range_succ, hC K (by omega), hAB K (by omega)]
    rcases Nat.mod_two_eq_zero_or_one K with h | h
    · have h1 : (K + 1 + 1) / 2 = (K + 1) / 2 + 1 := by omega
      have h2 : (K + 1) / 2 = K / 2 := by omega
      rw [ite_eq_left h, h1, h2]; ring
    · have h1 : (K + 1 + 1) / 2 = (K + 1) / 2 := by omega
      have h2 : (K + 1) / 2 = K / 2 + 1 := by omega
      rw [ite_eq_right (by omega), h1, h2]; ring

/-- **The path along a walk through the levels.** `v 0 = 1, v 1, …, v b` lie in different cosets of
the kernel, and the other cosets are those of `v b * c, v b * c ^ 2, …`. `u` lists the kernel in an
order whose steps are seen in turn from `v b` as `n'` and from `1` as `n`, up to inverses. The path
walks `u k * v 0, …, u k * v b` for every `k` in this order, back and forth, then each of the other
cosets of the kernel whole by `n`, with a step `c` before each. -/
theorem IsPQ.exists_path_levels (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) {Γ : Set G}
    {n n' c : G} (hn : φ n = 1) (hn1 : n ≠ 1) (hc : φ c ≠ 1) (hnΓ : n ∈ Γ) (hnΓi : n⁻¹ ∈ Γ)
    (hnΓ' : n' ∈ Γ) (hnΓi' : n'⁻¹ ∈ Γ) (hcΓ : c ∈ Γ) {b : ℕ} (hb : b < q) {v : ℕ → G}
    (hv0 : v 0 = 1) (hv : ∀ k ≤ b, ∀ l ≤ b, φ (v k) = φ (v l) → k = l)
    (hvc : ∀ k ≤ b, ∀ t < q - 1 - b, φ (v k) ≠ φ (v b) * φ c ^ (t + 1))
    (hvΓ : ∀ k < b, (v k)⁻¹ * v (k + 1) ∈ Γ ∧ ((v k)⁻¹ * v (k + 1))⁻¹ ∈ Γ) {u : ℕ → G}
    (hu : ∀ k, φ (u k) = 1) (hinj : ∀ k < p, ∀ l < p, u k = u l → k = l)
    (hu0 : ∀ k, k + 1 < p → k % 2 = 0 →
      (v b)⁻¹ * ((u k)⁻¹ * u (k + 1)) * v b = n' ∨
        (v b)⁻¹ * ((u k)⁻¹ * u (k + 1)) * v b = n'⁻¹)
    (hu1 : ∀ k, k + 1 < p → k % 2 = 1 → (u k)⁻¹ * u (k + 1) = n ∨ (u k)⁻¹ * u (k + 1) = n⁻¹) :
    ∃ w, IsCosetPath Γ ⊤ w ∧ ∀ x : Finset G, (∀ g, g⁻¹ ∈ x ↔ g ∈ x) →
      cnt x w (Fintype.card G - 1) = (p - 1) / 2 * (if n' ∈ x then 1 else 0) +
        ((p - 1) / 2 + (q - 1 - b) * (p - 1)) * (if n ∈ x then 1 else 0) +
          p * (∑ k ∈ range b, if (v k)⁻¹ * v (k + 1) ∈ x then 1 else 0) +
            (q - 1 - b) * (if c ∈ x then 1 else 0) := by
  have hp0 : 0 < p := hp.pos
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  have hord := h.orderOf_ker hp hn hn1
  have hb0 : 0 < b + 1 := by omega
  -- the place in `v` after `j` steps in the `k`-th coset
  obtain ⟨e, hedef⟩ : ∃ e : ℕ → ℕ → ℕ, ∀ k j, e k j = if k % 2 = 0 then j else b - j :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : ℕ → G, ∀ i, f1 i =
      u (i / (b + 1)) * v (e (i / (b + 1)) (i % (b + 1))) := ⟨_, fun _ => rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2 : ℕ → G, ∀ i, f2 i =
      u (p - 1) * v b * c * (n ^ (p - 1) * c) ^ (i / p) * n ^ (i % p) := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = p * (b + 1) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → G, ∀ i, f i = if i < P then f1 i else f2 (i - P) := ⟨_, fun _ => rfl⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hPpos : 0 < P := hP ▸ Nat.mul_pos hp0 hb0
  have hφ1 : ∀ i, φ (f1 i) = φ (v (e (i / (b + 1)) (i % (b + 1)))) := fun i => by
    rw [hf1, map_mul, hu, one_mul]
  have hφ2 : ∀ i, φ (f2 i) = φ (v b) * φ c ^ (i / p + 1) := fun i => by
    simp only [hf2, map_mul, map_pow, hu, hn, one_pow, one_mul, mul_one]
    rw [pow_succ', mul_assoc]
  have hmod : ∀ {L : ℕ}, 0 < L → ∀ i, i % L + 1 < L ∨ i % L + 1 = L := fun hL i => by
    have := Nat.mod_lt i hL; omega
  -- the steps inside a coset
  have hin : ∀ i, i % (b + 1) + 1 < b + 1 →
      (f1 i)⁻¹ * f1 (i + 1) = if i / (b + 1) % 2 = 0 then
        (v (i % (b + 1)))⁻¹ * v (i % (b + 1) + 1)
      else ((v (b - 1 - i % (b + 1)))⁻¹ * v (b - 1 - i % (b + 1) + 1))⁻¹ := by
    intro i hi
    obtain ⟨h1, h2⟩ := div_mod_succ_of_lt hb0 hi
    simp only [hf1, hedef]
    rw [h1, h2]
    split_ifs with hk
    · group
    · rw [show b - i % (b + 1) = b - 1 - i % (b + 1) + 1 by omega,
        show b - (i % (b + 1) + 1) = b - 1 - i % (b + 1) by omega]
      group
  -- the steps between two cosets
  have hout0 : ∀ i, i % (b + 1) + 1 = b + 1 → i / (b + 1) % 2 = 0 →
      (f1 i)⁻¹ * f1 (i + 1) =
        (v b)⁻¹ * ((u (i / (b + 1)))⁻¹ * u (i / (b + 1) + 1)) * v b := by
    intro i hi hk
    obtain ⟨h1, h2⟩ := div_mod_succ_of_eq hb0 hi
    simp only [hf1, hedef]
    rw [h1, h2, ite_eq_left hk, ite_eq_right (by omega), show i % (b + 1) = b by omega,
      Nat.sub_zero]
    group
  have hout1 : ∀ i, i % (b + 1) + 1 = b + 1 → i / (b + 1) % 2 = 1 →
      (f1 i)⁻¹ * f1 (i + 1) = (u (i / (b + 1)))⁻¹ * u (i / (b + 1) + 1) := by
    intro i hi hk
    obtain ⟨h1, h2⟩ := div_mod_succ_of_eq hb0 hi
    simp only [hf1, hedef]
    rw [h1, h2, ite_eq_right (by omega), ite_eq_left (by omega), show i % (b + 1) = b by omega,
      Nat.sub_self, hv0, mul_one, mul_one]
  -- the steps in the other cosets of the kernel
  have hflat : ∀ i, (f2 i)⁻¹ * f2 (i + 1) = if (i + 1) % p = 0 then c else n := by
    intro i
    rcases hmod hp0 i with h1 | h1
    · obtain ⟨h2, h3⟩ := div_mod_succ_of_lt hp0 h1
      simp only [hf2]
      rw [h2, h3, ite_eq_right (by omega), pow_succ]; group
    · obtain ⟨h2, h3⟩ := div_mod_succ_of_eq hp0 h1
      simp only [hf2]
      rw [h2, h3, ite_eq_left rfl, show i % p = p - 1 by omega, pow_succ, pow_zero]; group
  -- the step between the two parts
  have hlast : P - 1 = (p - 1) * (b + 1) + b := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [hP, Nat.succ_mul, Nat.add_sub_cancel]; omega
  have hjoin : (f1 (P - 1))⁻¹ * f2 0 = c := by
    obtain ⟨h1, h2⟩ := div_mod_add (L := b + 1) (a := p - 1) (b := b) (by omega)
    simp only [hf1, hf2, hedef]
    rw [hlast, h1, h2, ite_eq_left (by omega), Nat.zero_div, Nat.zero_mod]; group
  have hstep1 : ∀ i, i + 1 < P → (f i)⁻¹ * f (i + 1) = (f1 i)⁻¹ * f1 (i + 1) := fun i hi => by
    simp only [hf]; rw [ite_eq_left (by omega), ite_eq_left hi]
  have hstep2 : ∀ j, (f (P - 1 + j))⁻¹ * f (P - 1 + j + 1) = if j % p = 0 then c else n := by
    intro j
    rcases j with _ | j
    · simp only [hf]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.zero_mod, ite_eq_left rfl,
        show P - 1 + 0 + 1 - P = 0 by omega, Nat.add_zero, hjoin]
    · rw [← hflat j]
      simp only [hf]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show P - 1 + (j + 1) - P = j by omega,
        show P - 1 + (j + 1) + 1 - P = j + 1 by omega]
  have hrow : ∀ i, i < P → i / (b + 1) < p := fun i hi => by
    rwa [Nat.div_lt_iff_lt_mul hb0, ← hP]
  have hrow' : ∀ i, i + 1 < P → i % (b + 1) + 1 = b + 1 → i / (b + 1) + 1 < p := fun i hi h1 => by
    rw [← (div_mod_succ_of_eq hb0 h1).1]; exact hrow _ hi
  have hcard : Fintype.card G = P + (q - 1 - b) * p := by
    obtain ⟨d, rfl⟩ : ∃ d, q = b + 1 + d := ⟨q - (b + 1), by omega⟩
    rw [h.card, hP, show b + 1 + d - 1 - b = d by omega]; ring
  have hrow2 : ∀ i, P ≤ i → i < Fintype.card G → (i - P) / p < q - 1 - b := fun i hi hi' => by
    rw [Nat.div_lt_iff_lt_mul hp0]; omega
  have he : ∀ i, e (i / (b + 1)) (i % (b + 1)) < b + 1 := fun i => by
    have := Nat.mod_lt i hb0
    simp only [hedef]; split_ifs <;> omega
  -- the two parts do not meet
  have hne : ∀ i < P, ∀ j, P ≤ j → j < Fintype.card G → f1 i ≠ f2 (j - P) := by
    intro i hi j hj hj' hij
    have h1 := congrArg φ hij
    rw [hφ1, hφ2] at h1
    exact hvc _ (Nat.lt_succ_iff.1 (he i)) _ (hrow2 j hj hj') h1
  have hfinj : ∀ i < Fintype.card G, ∀ j < Fintype.card G, f i = f j → i = j := by
    intro i hi j hj hij
    simp only [hf] at hij
    split_ifs at hij with h1 h2 h2
    · have h3 := congrArg φ hij
      rw [hφ1, hφ1] at h3
      have h4 := hv _ (Nat.lt_succ_iff.1 (he i)) _ (Nat.lt_succ_iff.1 (he j)) h3
      simp only [hf1, h4] at hij
      have h5 := hinj _ (hrow i h1) _ (hrow j h2) (mul_right_cancel hij)
      have h6 : i % (b + 1) = j % (b + 1) := by
        have := Nat.mod_lt i hb0
        have := Nat.mod_lt j hb0
        simp only [hedef, h5] at h4
        split_ifs at h4 <;> omega
      rw [← Nat.mod_add_div i (b + 1), ← Nat.mod_add_div j (b + 1), h5, h6]
    · exact absurd hij (hne i h1 j (not_lt.1 h2) hj)
    · exact absurd hij.symm (hne j h2 i (not_lt.1 h1) hi)
    · have h3 := congrArg φ hij
      rw [hφ2, hφ2] at h3
      have h7 := hrow2 i (not_lt.1 h1) hi
      have h8 := hrow2 j (not_lt.1 h2) hj
      have h4 := pow_inj hc (i := (i - P) / p + 1) (j := (j - P) / p + 1) (by omega) (by omega)
        (mul_left_cancel h3)
      have h5 : (i - P) / p = (j - P) / p := by omega
      simp only [hf2, h5] at hij
      have h6 : (i - P) % p = (j - P) % p := pow_injOn_Iio_orderOf
        (by rw [hord]; exact Nat.mod_lt _ hp0) (by rw [hord]; exact Nat.mod_lt _ hp0)
        (mul_left_cancel hij)
      have h9 : i - P = j - P := by
        rw [← Nat.mod_add_div (i - P) p, ← Nat.mod_add_div (j - P) p, h5, h6]
      omega
  obtain ⟨hpath, hcnt⟩ := isCosetPath_translate (Γ := Γ) (f := f) (fun i _ => by
    rcases lt_or_ge (i + 1) P with hi | hi
    · rw [hstep1 i hi]
      rcases hmod hb0 i with h1 | h1
      · rw [hin i h1]
        split_ifs
        · exact (hvΓ _ (by omega)).1
        · exact (hvΓ _ (by omega)).2
      · rcases Nat.mod_two_eq_zero_or_one (i / (b + 1)) with h2 | h2
        · rw [hout0 i h1 h2]
          rcases hu0 _ (hrow' i hi h1) h2 with h3 | h3 <;> rw [h3] <;> assumption
        · rw [hout1 i h1 h2]
          rcases hu1 _ (hrow' i hi h1) h2 with h3 | h3 <;> rw [h3] <;> assumption
    · obtain ⟨j, rfl⟩ : ∃ j, i = P - 1 + j := ⟨i - (P - 1), by omega⟩
      rw [hstep2 j]; split_ifs <;> assumption) hfinj
  refine ⟨_, hpath, fun X hX => ?_⟩
  rw [hcnt, cnt, show Fintype.card G - 1 = P - 1 + (q - 1 - b) * p by omega, sum_range_add,
    sum_rows_head hp0 (A := if c ∈ X then 1 else 0) (C := if n ∈ X then 1 else 0) _ fun j => by
      rw [hstep2 j]
      by_cases h1 : j % p = 0
      · simp only [ite_eq_left h1]
      · simp only [ite_eq_right h1]]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ k, g k = if (v k)⁻¹ * v (k + 1) ∈ X then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hC : ∀ k < p, ∑ j ∈ range b,
      (if (f (k * (b + 1) + j))⁻¹ * f (k * (b + 1) + j + 1) ∈ X then 1 else 0) =
        ∑ j ∈ range b, g j := by
    intro k hk
    have h1 : (k + 1) * (b + 1) ≤ P := hP ▸ Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at h1
    have h2 : ∀ j < b, (if (f (k * (b + 1) + j))⁻¹ * f (k * (b + 1) + j + 1) ∈ X then 1 else 0) =
        if k % 2 = 0 then g j else g (b - 1 - j) := by
      intro j hj
      obtain ⟨h3, h4⟩ := div_mod_add (L := b + 1) (a := k) (b := j) (by omega)
      rw [hstep1 _ (by omega), hin _ (by rw [h4]; omega), h3, h4, hg, hg]
      by_cases h5 : k % 2 = 0
      · simp only [ite_eq_left h5]
      · simp only [ite_eq_right h5, hX]
    rw [sum_congr rfl fun j hj => h2 j (mem_range.1 hj)]
    by_cases h5 : k % 2 = 0
    · simp only [ite_eq_left h5]
    · simp only [ite_eq_right h5]
      exact sum_range_reflect g b
  have hAB : ∀ k < p - 1,
      (if (f (k * (b + 1) + b))⁻¹ * f (k * (b + 1) + b + 1) ∈ X then 1 else 0) =
        if k % 2 = 0 then (if n' ∈ X then 1 else 0) else if n ∈ X then 1 else 0 := by
    intro k hk
    have h1 : (k + 1 + 1) * (b + 1) ≤ P := hP ▸ Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul, Nat.succ_mul] at h1
    obtain ⟨h2, h3⟩ := div_mod_add (L := b + 1) (a := k) (b := b) (by omega)
    rw [hstep1 (k * (b + 1) + b) (by omega)]
    have h6 : ∀ g y : G, g = y ∨ g = y⁻¹ → (g ∈ X ↔ y ∈ X) := by
      rintro g y (rfl | rfl)
      · rfl
      · exact hX y
    rcases Nat.mod_two_eq_zero_or_one k with h4 | h4
    · rw [ite_eq_left h4, hout0 _ (by omega) (by rwa [h2]), h2]
      simp only [h6 _ _ (hu0 k (by omega) h4)]
    · rw [ite_eq_right (show ¬ k % 2 = 0 by omega), hout1 _ (by omega) (by rwa [h2]), h2]
      simp only [h6 _ _ (hu1 k (by omega) h4)]
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  rw [hlast, sum_range_add, sum_rows_total _ (fun k hk => hC k (by omega)) hAB, hC _ (by omega),
    sum_congr rfl fun j _ => (hg j).symm, hm, Nat.add_sub_cancel,
    show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]
  ring

/-- **The path along two levels.** `u` lists the kernel in an order whose steps are seen in turn
from the level `b` as `n'` and from the level `0` as `n`, up to inverses. The path walks the levels
`0, …, b` of every coset of `⟨c⟩` in this order, back and forth, then each of the other levels whole
by `n`. -/
theorem IsPQ.exists_path_arc (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) {Γ : Set G} {n n' c : G}
    (hn : φ n = 1) (hn1 : n ≠ 1) (hc : φ c ≠ 1) (hnΓ : n ∈ Γ) (hnΓi : n⁻¹ ∈ Γ) (hnΓ' : n' ∈ Γ)
    (hnΓi' : n'⁻¹ ∈ Γ) (hcΓ : c ∈ Γ) (hcΓ' : c⁻¹ ∈ Γ) {b : ℕ} (hb : b < q) {u : ℕ → G}
    (hu : ∀ k, φ (u k) = 1) (hinj : ∀ k < p, ∀ l < p, u k = u l → k = l)
    (hu0 : ∀ k, k + 1 < p → k % 2 = 0 →
      (c ^ b)⁻¹ * ((u k)⁻¹ * u (k + 1)) * c ^ b = n' ∨
        (c ^ b)⁻¹ * ((u k)⁻¹ * u (k + 1)) * c ^ b = n'⁻¹)
    (hu1 : ∀ k, k + 1 < p → k % 2 = 1 → (u k)⁻¹ * u (k + 1) = n ∨ (u k)⁻¹ * u (k + 1) = n⁻¹) :
    ∃ w, IsCosetPath Γ ⊤ w ∧ ∀ x : Finset G, (∀ g, g⁻¹ ∈ x ↔ g ∈ x) →
      cnt x w (Fintype.card G - 1) = (p - 1) / 2 * (if n' ∈ x then 1 else 0) +
        ((p - 1) / 2 + (q - 1 - b) * (p - 1)) * (if n ∈ x then 1 else 0) +
          (p * b + (q - 1 - b)) * (if c ∈ x then 1 else 0) := by
  have hvv : ∀ k, (c ^ k)⁻¹ * c ^ (k + 1) = c := fun k => by rw [pow_succ]; group
  obtain ⟨w, hw, hcnt⟩ := h.exists_path_levels hp hp2 hn hn1 hc hnΓ hnΓi hnΓ' hnΓi' hcΓ hb
    (v := fun k => c ^ k) (pow_zero c)
    (fun k hk l hl hkl => pow_inj hc (hk.trans_lt hb) (hl.trans_lt hb) (by simpa using hkl))
    (fun k hk t ht hkt => by
      rw [map_pow, map_pow, ← pow_add] at hkt
      have := pow_inj hc (hk.trans_lt hb) (by omega) hkt
      omega)
    (fun k _ => by rw [hvv]; exact ⟨hcΓ, hcΓ'⟩) hu hinj hu0 hu1
  refine ⟨w, hw, fun x hx => ?_⟩
  rw [hcnt x hx]
  simp only [hvv, sum_const, card_range, smul_eq_mul]
  ring

/-- **The inequality along two levels.** `u` lists the kernel in an order whose steps are seen in
turn from the level `b` as a step `n'` of `S` and from the level `0` as a step `n` of `S`, up to
inverses, with `q < 2 b`. A weighting that is at most `0` along every Hamiltonian path and at every
colour of the kernel has a total on the kernel that outweighs its value at `c`. -/
theorem IsPQ.arc_nonpos (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (S : Finset G) {n n' c : G}
    (hcΓ : c ∈ steps (S : Set G)) (hc : φ c ≠ 1) (hnΓ : n ∈ steps (S : Set G)) (hn : φ n = 1)
    (hnS' : n' ∈ steps (S : Set G)) (hn' : φ n' = 1) {b : ℕ} (hb : b < q) (hqb : q < 2 * b)
    {u : ℕ → G} (hu : ∀ k, φ (u k) = 1) (hinj : ∀ k < p, ∀ l < p, u k = u l → k = l)
    (hu0 : ∀ k, k + 1 < p → k % 2 = 0 →
      (c ^ b)⁻¹ * ((u k)⁻¹ * u (k + 1)) * c ^ b = n' ∨
        (c ^ b)⁻¹ * ((u k)⁻¹ * u (k + 1)) * c ^ b = n'⁻¹)
    (hu1 : ∀ k, k + 1 < p → k % 2 = 1 → (u k)⁻¹ * u (k + 1) = n ∨ (u k)⁻¹ * u (k + 1) = n⁻¹)
    {F : Finset G → ℚ} (hno : ∀ w, IsCosetPath (steps (S : Set G)) ⊤ w →
      ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x ≤ 0)
    (hneg : ∀ m ∈ kerColours φ S, F m ≤ 0) :
    ∑ m ∈ kerColours φ S, F m + F {c, c⁻¹} ≤ 0 := by
  have hinv : ∀ g ∈ steps (S : Set G), g⁻¹ ∈ steps (S : Set G) := fun g hg =>
    ⟨inv_ne_one.2 hg.1, by rw [inv_inv]; exact hg.2.symm⟩
  have hn1 : n ≠ 1 := hnΓ.1
  obtain ⟨w, hw, hcnt⟩ := h.exists_path_arc hp hp2 hn hn1 hc hnΓ (hinv _ hnΓ) hnS' (hinv _ hnS') hcΓ
    (hinv _ hcΓ) hb hu hinj hu0 hu1
  have h1 := hno w hw
  set A := (p - 1) / 2 with hA
  set A' := (p - 1) / 2 + (q - 1 - b) * (p - 1) with hA'
  set B := p * b + (q - 1 - b) with hB
  have h2 : ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x =
      A * F {n', n'⁻¹} + A' * F {n, n⁻¹} + B * F {c, c⁻¹} := by
    rw [← sum_colours_mem S F (pair_mem_colours hnΓ), ← sum_colours_mem S F (pair_mem_colours hnS'),
      ← sum_colours_mem S F (pair_mem_colours hcΓ), mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [hcnt x fun g => inv_mem_colour hx]
    push_cast
    ring
  rw [h2] at h1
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
  set X := ∑ m ∈ kerColours φ S, F m
  have h3 := mul_le_mul_of_nonneg_left (hsingle n' hnS' hn') (Nat.cast_nonneg (α := ℚ) A)
  have h4 := mul_le_mul_of_nonneg_left (hsingle n hnΓ hn) (Nat.cast_nonneg (α := ℚ) A')
  have hBpos : 0 < B := by
    have : 0 < p * b := Nat.mul_pos hp.pos (by omega)
    omega
  have hAB : A + A' ≤ B := by
    obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have h5 : (q - 1 - b + 1) * d ≤ b * d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h5
    simp only [hA, hA', hB, Nat.add_sub_cancel, Nat.succ_mul, mul_comm d b]
    omega
  have h6 : (0 : ℚ) ≤ B - (A + A') := sub_nonneg.2 (by exact_mod_cast hAB)
  have h7 := mul_nonpos_of_nonneg_of_nonpos h6 hX
  refine nonpos_of_mul_nonpos_right (a := (B : ℚ)) ?_ (by exact_mod_cast hBpos)
  linarith

/-- **One class on the line, and an order of the kernel seen from two levels.** All the elements of
`S` outside the kernel are `c` or `c⁻¹`, and `u` lists the kernel in an order whose steps are seen
in turn from the level `b` as a step `n'` of `S` and from the level `0` as a step `n` of `S`, up to
inverses, with `q < 2 b`. Then `mulCayley S` has a fair traversal. -/
theorem IsPQ.fair_of_arc (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (S : Finset G) {n n' c : G} (hcΓ : c ∈ steps (S : Set G)) (hc : φ c ≠ 1)
    (hSc : ∀ s ∈ S, φ s ≠ 1 → s = c ∨ s = c⁻¹) (hnΓ : n ∈ steps (S : Set G)) (hn : φ n = 1)
    (hnS' : n' ∈ steps (S : Set G)) (hn' : φ n' = 1) {b : ℕ} (hb : b < q) (hqb : q < 2 * b)
    {u : ℕ → G} (hu : ∀ k, φ (u k) = 1) (hinj : ∀ k < p, ∀ l < p, u k = u l → k = l)
    (hu0 : ∀ k, k + 1 < p → k % 2 = 0 →
      (c ^ b)⁻¹ * ((u k)⁻¹ * u (k + 1)) * c ^ b = n' ∨
        (c ^ b)⁻¹ * ((u k)⁻¹ * u (k + 1)) * c ^ b = n'⁻¹)
    (hu1 : ∀ k, k + 1 < p → k % 2 = 1 → (u k)⁻¹ * u (k + 1) = n ∨ (u k)⁻¹ * u (k + 1) = n⁻¹) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hn1 : n ≠ 1 := hnΓ.1
  have hout : ∃ s ∈ S, φ s ≠ 1 ∧ ({s, s⁻¹} : Finset G) = {c, c⁻¹} := by
    rcases hcΓ.2 with h1 | h1
    · exact ⟨c, h1, hc, rfl⟩
    · exact ⟨c⁻¹, h1, by rwa [map_inv, inv_ne_one], by rw [inv_inv, pair_comm]⟩
  have hin : ∃ s ∈ S, φ s = 1 ∧ s ≠ 1 := by
    rcases hnΓ.2 with h1 | h1
    · exact ⟨n, h1, hn, hn1⟩
    · exact ⟨n⁻¹, h1, by rw [map_inv, hn, inv_one], inv_ne_one.2 hn1⟩
  obtain ⟨s, hsS, hs, hsc⟩ := hout
  refine h.fair_of_ker_nonpos hp hp2 hq2 S ⟨s, hsS, hs⟩ hin fun F hno hneg _ => ?_
  -- the only colour outside the kernel
  have hO : outColours φ S = {({c, c⁻¹} : Finset G)} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2
      (hsc ▸ pair_mem_outColours hsS hs))
    obtain ⟨g, hg, -, rfl⟩ := mem_colours.1 (outColours_subset hx)
    rw [mem_singleton]
    rcases hSc g hg (map_ne_one_of_mem hx (mem_insert_self _ _)) with rfl | rfl
    · rfl
    · rw [inv_inv, pair_comm]
  rw [hO, sum_singleton]
  exact h.arc_nonpos hp hp2 S hcΓ hc hnΓ hn hnS' hn' hb hqb hu hinj hu0 hu1 hno hneg

/-- **A step of the kernel and one of its conjugates.** The elements of `S` outside the kernel are
`c` and `c⁻¹`, and `S` has a step `n` of the kernel with the step `c ^ m * n * c ^ (-m)`, where
`0 < m` and `2 m < q`. Then `mulCayley S` has a fair traversal. -/
theorem IsPQ.fair_of_conj_pow (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (S : Finset G) {n c : G} (hcS : c ∈ S) (hc : φ c ≠ 1)
    (hSc : ∀ s ∈ S, φ s ≠ 1 → s = c ∨ s = c⁻¹) (hnS : n ∈ S) (hn : φ n = 1) (hn1 : n ≠ 1) {m : ℕ}
    (hm : 0 < m) (hmq : 2 * m < q) (hnS' : c ^ m * n * (c ^ m)⁻¹ ∈ steps (S : Set G)) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hord := h.orderOf_ker hp hn hn1
  have hcm : (c ^ (q - m))⁻¹ = c ^ m := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, show q - m + m = q by omega, h.pow_eq_one hc]
  have hst : ∀ k, (n ^ k)⁻¹ * n ^ (k + 1) = n := fun k => by rw [pow_succ]; group
  refine h.fair_of_arc hp hp2 hq2 S ⟨fun h1 => hc (by rw [h1, map_one]), Or.inl hcS⟩ hc hSc
    ⟨hn1, Or.inl hnS⟩ hn hnS' ?_ (b := q - m) (by omega) (by omega)
    (u := fun k => n ^ k) (fun k => by rw [map_pow, hn, one_pow])
    (fun k hk l hl hkl => pow_injOn_Iio_orderOf (by rwa [hord]) (by rwa [hord]) hkl)
    (fun k _ _ => Or.inl ?_) fun k _ _ => Or.inl (hst k)
  · rw [map_mul, map_mul, hn, mul_one, map_inv, mul_inv_cancel]
  · rw [hst, hcm, ← hcm, inv_inv]

end Arc

/-- **A step of order `p` with one of its conjugates.** Let `G` be a non-abelian group of order
`p q`, with `q < p` primes and `q ≠ 2`, and `S` a set that generates `G`. Suppose that `S` has an
element `n` of order `p`, an element `c` of order `q`, the conjugate `c ^ j * n * (c ^ j)⁻¹` for
some `j` that is not a multiple of `q`, or the inverse of that conjugate, and no element but `1`, `c`,
`c⁻¹` in the subgroup of `c`. Then `mulCayley S` has a nonempty list of Hamiltonian paths that use
every edge the same positive number of times.

The last hypothesis is used only when the elements of order `q` of `S` all lie in the subgroup of
`c`; otherwise `fair_order_pq` applies. -/
theorem fair_order_pq_of_conj_pow {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    {n c : G} (hnS : n ∈ S) (hn : orderOf n = p) (hcS : c ∈ S) (hc : orderOf c = q) {j : ℕ}
    (hj : ¬ q ∣ j) (hconj : c ^ j * n * (c ^ j)⁻¹ ∈ S ∨ (c ^ j * n * (c ^ j)⁻¹)⁻¹ ∈ S)
    (hone : ∀ s ∈ S, s ∈ Subgroup.zpowers c → s = 1 ∨ s = c ∨ s = c⁻¹) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  have := hq.two_le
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
  -- the exponent, reduced modulo `q`
  have hcj : c ^ j = c ^ (j % q) := by rw [← hc, pow_mod_orderOf]
  have hj0 : 0 < j % q := Nat.pos_of_ne_zero fun h1 => hj (Nat.dvd_of_mod_eq_zero h1)
  have hjq := Nat.mod_lt j hq.pos
  rw [hcj] at hconj
  set i := j % q
  have hne : c ^ i * n * (c ^ i)⁻¹ ≠ 1 := by rwa [Ne, conj_eq_one_iff]
  rcases lt_or_ge (2 * i) q with hi | hi
  · exact h.fair_of_conj_pow hp (by omega) hq2 S hcS hφc hSc hnS hφn hn1 hj0 hi ⟨hne, hconj⟩
  · -- the conjugate is the first step, and `n` its conjugate by `c ^ (q - i)`
    have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have hback : c ^ (q - i) * (c ^ i * n * (c ^ i)⁻¹) * (c ^ (q - i))⁻¹ = n := by
      have h1 : c ^ (q - i) * c ^ i = 1 := by
        rw [← pow_add, show q - i + i = q by omega, ← hc, pow_orderOf_eq_one]
      calc _ = (c ^ (q - i) * c ^ i) * n * (c ^ (q - i) * c ^ i)⁻¹ := by group
        _ = n := by rw [h1]; group
    have hφ' : φ (c ^ i * n * (c ^ i)⁻¹) = 1 := by
      rw [map_mul, map_mul, hφn, mul_one, map_inv, mul_inv_cancel]
    rcases hconj with h1 | h1
    · exact h.fair_of_conj_pow hp (by omega) hq2 S hcS hφc hSc h1 hφ' hne (m := q - i) (by omega)
        (by omega) (by rw [hback]; exact ⟨hn1, Or.inl hnS⟩)
    · refine h.fair_of_conj_pow hp (by omega) hq2 S hcS hφc hSc h1 (by rw [map_inv, hφ', inv_one])
        (inv_ne_one.2 hne) (m := q - i) (by omega) (by omega) ?_
      rw [← conj_inv, hback]
      exact ⟨inv_ne_one.2 hn1, Or.inr (by rwa [inv_inv])⟩

end FairOrderPQ
