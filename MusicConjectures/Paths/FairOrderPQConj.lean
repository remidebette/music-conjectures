module

public import MusicConjectures.Paths.FairLineMix

/-!
# Fair traversals when a step of the normal subgroup comes with its conjugate

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "One line outside N", "A step of
N together with its conjugate") for the non-abelian groups `G` of order `p q`, `q < p` odd primes,
with normal subgroup `N` of order `p`, when the elements of `S` outside `N` all lie in one subgroup
of order `q` (the *line*). `FairOrderThreePrime.lean` needs a turning order of `ℤ/p` there, which is
open in general for `q ≥ 5`. Here none is needed, and no table: the result holds for every `p` and
`q`.

**Theorem** (`fair_order_pq_of_conj_all`). Let `S` generate `G`. If for every `c` in `S` outside `N`
the set `S` has some `n ≠ 1` of `N` together with `c * n * c⁻¹` or its inverse, then `mulCayley S`
has a fair traversal.

**Theorem** (`fair_order_pq_of_conj`). The same when this is known for one `c` only and `S` has no
other element than `1`, `c`, `c⁻¹` in the subgroup of `c`.

Proof. The *snake* (`IsPQ.exists_path_snake`) takes the cosets `n ^ k ⟨c⟩` in the order
`k = 0, 1, 2, …` and walks each whole, from `n ^ k` to `n ^ k * c⁻¹` by `c` when `k` is even, and
back by `c⁻¹` when `k` is odd. At the end `n ^ k * c⁻¹` the step `c * n * c⁻¹` leads to
`n ^ (k + 1) * c⁻¹`, and at the end `n ^ k` the step `n` leads to `n ^ (k + 1)`. So it is a
Hamiltonian path with `(p - 1) / 2` steps of each of the two classes of `N` and `p (q - 1)` steps of
the class of `c`. It is mixed with the paths that walk the cosets of `N` (`IsPQ.exists_path_ker`) by
duality (`IsPQ.fair_of_pair_sums`): a weighting of the colours that is at most `0` along every
Hamiltonian path has total at most `0`.

Not covered: the sets with one line in which some class of the line has no such pair, `S = {n, c}`
first.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}

section Line

variable {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime]

/-- The sum over `K` rows of `b + 1` terms, each row ending with `A` or `B` in turn. -/
theorem sum_rows {s : ℕ → ℕ} {b A B C : ℕ} (K : ℕ)
    (hC : ∀ k < K, ∀ j < b, s (k * (b + 1) + j) = C)
    (hAB : ∀ k < K, s (k * (b + 1) + b) = if k % 2 = 0 then A else B) :
    ∑ i ∈ range (K * (b + 1)), s i = K * b * C + (K + 1) / 2 * A + K / 2 * B := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, sum_range_add, ih (fun k hk => hC k (by omega)) fun k hk => hAB k (by omega),
      sum_range_succ, sum_congr rfl fun j hj => hC K (by omega) j (mem_range.1 hj), hAB K (by omega), sum_const, card_range,
      smul_eq_mul]
    rcases Nat.mod_two_eq_zero_or_one K with h | h
    · have h1 : (K + 1 + 1) / 2 = (K + 1) / 2 + 1 := by omega
      have h2 : (K + 1) / 2 = K / 2 := by omega
      rw [ite_eq_left h, h1, h2]; ring
    · have h1 : (K + 1 + 1) / 2 = (K + 1) / 2 := by omega
      have h2 : (K + 1) / 2 = K / 2 + 1 := by omega
      rw [ite_eq_right (by omega), h1, h2]; ring

/-- **The snake.** The path that walks each coset `n ^ k ⟨c⟩` whole, by `c` and by `c⁻¹` in turn,
and steps to the next one by `c * n * c⁻¹` and by `n` in turn. -/
theorem IsPQ.exists_path_snake (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) {Γ : Set G} {n c : G}
    (hn : φ n = 1) (hn1 : n ≠ 1) (hc : φ c ≠ 1) (hnΓ : n ∈ Γ) (hnΓ' : c * n * c⁻¹ ∈ Γ)
    (hcΓ : c ∈ Γ) (hcΓ' : c⁻¹ ∈ Γ) :
    ∃ w, IsCosetPath Γ ⊤ w ∧ ∀ x : Finset G, (c⁻¹ ∈ x ↔ c ∈ x) →
      cnt x w (Fintype.card G - 1) = (p - 1) / 2 * (if n ∈ x then 1 else 0) +
        (p - 1) / 2 * (if c * n * c⁻¹ ∈ x then 1 else 0) +
          p * (q - 1) * (if c ∈ x then 1 else 0) := by
  have hq0 : 0 < q := hq.1.pos
  have hord := h.orderOf_ker hp hn hn1
  have hcq : c ^ q = 1 := h.pow_eq_one hc
  obtain ⟨b, hb⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  have hcb : c ^ b = c⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ← hb, hcq])
  -- the exponent of `c` after `j` steps in the `k`-th coset
  let e : ℕ → ℕ → ℕ := fun k j => if k % 2 = 0 then j else b - j
  let f : ℕ → G := fun i => n ^ (i / q) * c ^ e (i / q) (i % q)
  have hφ : ∀ k j, φ (n ^ k * c ^ j) = φ c ^ j := fun k j => by
    rw [map_mul, map_pow, map_pow, hn, one_pow, one_mul]
  -- the steps inside a coset
  have hin : ∀ i, i % q + 1 < q → (f i)⁻¹ * f (i + 1) = if i / q % 2 = 0 then c else c⁻¹ := by
    intro i hi
    obtain ⟨h1, h2⟩ := div_mod_succ_of_lt hq0 hi
    simp only [f, e]
    rw [h1, h2]
    split_ifs with hk
    · rw [pow_succ]; group
    · obtain ⟨j, hj⟩ : ∃ j, b - i % q = j + 1 := ⟨b - i % q - 1, by omega⟩
      rw [hj, show b - (i % q + 1) = j by omega, pow_succ]; group
  -- the steps between cosets
  have hout : ∀ i, i % q + 1 = q →
      (f i)⁻¹ * f (i + 1) = if i / q % 2 = 0 then c * n * c⁻¹ else n := by
    intro i hi
    obtain ⟨h1, h2⟩ := div_mod_succ_of_eq hq0 hi
    simp only [f, e]
    rw [h1, h2, show i % q = b by omega]
    split_ifs with hk hk' hk'
    · omega
    · rw [Nat.sub_zero, hcb, pow_succ]; group
    · rw [Nat.sub_self, pow_succ]; group
    · omega
  have hmod : ∀ i, i % q + 1 < q ∨ i % q + 1 = q := fun i => by
    have := Nat.mod_lt i hq0; omega
  have hfinj : ∀ i < Fintype.card G, ∀ j < Fintype.card G, f i = f j → i = j := by
    have hdiv : ∀ i < Fintype.card G, i / q < p := fun i hi => by
      rwa [Nat.div_lt_iff_lt_mul hq0, ← h.card]
    have he : ∀ i, e (i / q) (i % q) < q := fun i => by
      have := Nat.mod_lt i hq0
      simp only [e]; split_ifs <;> omega
    intro i hi j hj hij
    have h1 := congrArg φ hij
    simp only [f, hφ] at h1
    have h2 := pow_inj hc (he i) (he j) h1
    simp only [f, h2] at hij
    have h3 : i / q = j / q := pow_injOn_Iio_orderOf (by rw [hord]; exact hdiv i hi)
      (by rw [hord]; exact hdiv j hj) (mul_right_cancel hij)
    have h4 : i % q = j % q := by
      have := Nat.mod_lt i hq0
      have := Nat.mod_lt j hq0
      simp only [e, h3] at h2
      split_ifs at h2 <;> omega
    rw [← Nat.mod_add_div i q, ← Nat.mod_add_div j q, h3, h4]
  obtain ⟨hpath, hcnt⟩ := isCosetPath_translate (Γ := Γ) (f := f) (fun i _ => by
    rcases hmod i with h1 | h1
    · rw [hin i h1]; split_ifs <;> assumption
    · rw [hout i h1]; split_ifs <;> assumption) hfinj
  refine ⟨_, hpath, fun X hcX => ?_⟩
  rw [hcnt, cnt]
  have hC : ∀ k, ∀ j < b, (if (f (k * (b + 1) + j))⁻¹ * f (k * (b + 1) + j + 1) ∈ X then 1 else 0) =
      if c ∈ X then 1 else 0 := by
    intro k j hj
    rw [← hb, hin _ (by rw [(div_mod_add (by omega)).2]; omega)]
    split_ifs <;> simp_all
  have hAB : ∀ k < p - 1,
      (if (f (k * (b + 1) + b))⁻¹ * f (k * (b + 1) + b + 1) ∈ X then 1 else 0) =
        if k % 2 = 0 then (if c * n * c⁻¹ ∈ X then 1 else 0) else if n ∈ X then 1 else 0 := by
    intro k _
    rw [← hb, hout _ (by rw [(div_mod_add (by omega)).2]; omega), (div_mod_add (by omega)).1]
    split_ifs <;> rfl
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have hlen : Fintype.card G - 1 = (p - 1) * (b + 1) + b := by
    rw [h.card, hb, hm, Nat.add_sub_cancel, Nat.succ_mul]; omega
  rw [hlen, sum_range_add, sum_rows _ (fun k _ => hC k) hAB, sum_congr rfl fun j hj => hC _ j (mem_range.1 hj),
    sum_const, card_range, smul_eq_mul, hb, hm, Nat.add_sub_cancel, Nat.add_sub_cancel,
    show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]
  ring

/-- At most `(q - 1) / 2` colours lie in one subgroup of order `q`. -/
theorem IsPQ.two_mul_card_outColours (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (S : Finset G) (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, φ s ≠ 1 → s ∈ H) :
    2 * (outColours φ S).card + 1 ≤ q := by
  have hself : ∀ g : G, g ∈ ({g, g⁻¹} : Finset G) := fun g => mem_insert_self _ _
  have hOS : outColours φ S ⊆ colours S := outColours_subset
  have hO : ∀ c ∈ outColours φ S, ∀ x ∈ c, φ x ≠ 1 := fun c hc x hx => map_ne_one_of_mem hc hx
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

/-- **The mixture.** `S` has an element outside the kernel and one other than `1` in it. Let `F` be a
weighting of the colours that is at most `0` along every Hamiltonian path. If every such `F` that is
at most `0` at the colours of the kernel, with a positive total outside it, has total at most `0`,
then `mulCayley S` has a fair traversal.

The paths that walk the cosets of the kernel (`IsPQ.exists_path_ker`) give the rest: they are enough
when the total outside the kernel is at most `0`, and otherwise they make `F` at most `0` at every
colour of the kernel. -/
theorem IsPQ.fair_of_ker_nonpos (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (S : Finset G) (hout : ∃ s ∈ S, φ s ≠ 1) (hin : ∃ s ∈ S, φ s = 1 ∧ s ≠ 1)
    (hmain : ∀ F : Finset G → ℚ, (∀ w, IsCosetPath (steps (S : Set G)) ⊤ w →
      ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x ≤ 0) →
      (∀ m ∈ kerColours φ S, F m ≤ 0) → 0 < ∑ c ∈ outColours φ S, F c →
        ∑ m ∈ kerColours φ S, F m + ∑ c ∈ outColours φ S, F c ≤ 0) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  obtain ⟨n0, hn0S, hn0, hn01⟩ := hin
  obtain ⟨s0, hs0S, hs0⟩ := hout
  refine fair_of_dual S ⟨n0, hn0S, hn01⟩ fun F hF => ?_
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  have hself : ∀ g : G, g ∈ ({g, g⁻¹} : Finset G) := fun g => mem_insert_self _ _
  have hO1 : 1 ≤ (outColours φ S).card := card_pos.2 ⟨_, pair_mem_outColours hs0S hs0⟩
  have hMcard := h.card_kerColours (S := S) hp hp2 hq2
  have i1 := h.sum_ker_nonpos hp hno
  rw [h.sum_card_mul hp hp2 hq2] at hF
  have hOS : outColours φ S ⊆ colours S := outColours_subset
  have hMS : kerColours φ S ⊆ colours S := kerColours_subset
  have hO : ∀ c ∈ outColours φ S, ∀ x ∈ c, φ x ≠ 1 := fun c hc x hx => map_ne_one_of_mem hc hx
  have hM : ∀ c ∈ kerColours φ S, ∀ x ∈ c, φ x = 1 := fun c hc x hx => map_eq_one_of_mem hc hx
  have hMmem : ∀ n ∈ steps (S : Set G), φ n = 1 → ({n, n⁻¹} : Finset G) ∈ kerColours φ S :=
    fun n hnS hn => mem_filter.2 ⟨pair_mem_colours hnS, fun h1 => h1 n (hself n) hn⟩
  set O := outColours φ S
  set M := kerColours φ S
  have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (lt_of_le_of_ne hq.1.two_le hq2.symm : 2 < q)
  have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast (lt_of_le_of_ne hp.two_le hp2.symm : 2 < p)
  have hM' : 2 * (M.card : ℚ) + 1 ≤ p := by exact_mod_cast hMcard
  have hO1' : (1 : ℚ) ≤ O.card := by exact_mod_cast hO1
  have hK : (0 : ℚ) < O.card * (q * (p - 1)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  rcases le_or_gt (∑ c ∈ O, F c) 0 with hY | hY
  · -- the paths that walk the cosets of the kernel are enough
    have hle : (M.card : ℚ) * (q - 1) ≤ O.card * (q * (p - 1)) := by
      calc (M.card : ℚ) * (q - 1) ≤ (p - 1) * q := by apply mul_le_mul <;> linarith
        _ = 1 * (q * (p - 1)) := by ring
        _ ≤ O.card * (q * (p - 1)) :=
          mul_le_mul_of_nonneg_right hO1' (mul_nonneg (by linarith) (by linarith))
    have h1 := mul_pos hK (by linarith : 0 < ∑ m ∈ M, F m + ∑ c ∈ O, F c)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle) hY
    linarith
  · -- `F` is negative on the kernel
    have hneg : ∀ m ∈ M, F m ≤ 0 := by
      intro m hm
      obtain ⟨n, -, -, rfl⟩ := mem_colours.1 (hMS hm)
      have h1 := sum_pairs_nonpos (M := {({n, n⁻¹} : Finset G)}) (O := O) (F := F)
        (α := q * (p - 1)) (β := q - 1) fun m' hm' c hc => by
          rw [mem_singleton.1 hm']
          obtain ⟨s, -, -, rfl⟩ := mem_colours.1 (hOS hc)
          exact h.path_ker_nonpos hp hno (mem_steps_of_mem_colour (hMS hm) (hself n))
            (hM _ hm n (hself n)) (mem_steps_of_mem_colour (hOS hc) (hself s))
            (hO _ hc s (hself s))
      rw [card_singleton, sum_singleton, Nat.cast_one, one_mul] at h1
      have h2 : 0 < ((q : ℚ) - 1) * ∑ c ∈ O, F c := mul_pos (by linarith) hY
      exact (nonpos_of_mul_nonpos_right (by linarith) hK)
    exact absurd (hmain F hno hneg hY) (not_le.2 (by linarith))

/-- **The mixture, with two classes of the kernel.** All the elements of `S` outside the kernel lie
in one subgroup of order `q`, and `S` has an element outside the kernel and one other than `1` in
it. Suppose that for every weighting `F` of the colours that is at most `0` along every Hamiltonian
path, and every `c` in `S` outside the kernel, there are steps `n` and `n'` in the kernel with
`α (F n + F n') + β F c ≤ 0` for some `α ≥ 0` and `β > 0` with `α (q - 1) ≤ β`. Then `mulCayley S`
has a fair traversal.

`IsPQ.fair_of_pairs` asks for such an inequality for every step of the kernel; here one pair for
each `c` is enough. If the total of `F` outside the kernel is positive, the paths that walk the
cosets of the kernel make `F` negative at every colour of the kernel, so `F n` and `F n'` are at
least the total of `F` there. -/
theorem IsPQ.fair_of_pair_sums (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (S : Finset G) (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, φ s ≠ 1 → s ∈ H)
    (hout : ∃ s ∈ S, φ s ≠ 1) (hin : ∃ s ∈ S, φ s = 1 ∧ s ≠ 1)
    (hpair : ∀ F : Finset G → ℚ, (∀ w, IsCosetPath (steps (S : Set G)) ⊤ w →
      ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x ≤ 0) →
      ∀ c ∈ S, φ c ≠ 1 → ∃ n n', n ∈ steps (S : Set G) ∧ φ n = 1 ∧ n' ∈ steps (S : Set G) ∧
        φ n' = 1 ∧ ∃ α β : ℚ, 0 ≤ α ∧ 0 < β ∧ α * (q - 1) ≤ β ∧
          α * (F {n, n⁻¹} + F {n', n'⁻¹}) + β * F {c, c⁻¹} ≤ 0) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  refine h.fair_of_ker_nonpos hp hp2 hq2 S hout hin fun F hno hneg hY => ?_
  have hO : ∀ c ∈ outColours φ S, ∀ x ∈ c, φ x ≠ 1 := fun c hc x hx => map_ne_one_of_mem hc hx
  have hself : ∀ g : G, g ∈ ({g, g⁻¹} : Finset G) := fun g => mem_insert_self _ _
  have hMmem : ∀ n ∈ steps (S : Set G), φ n = 1 → ({n, n⁻¹} : Finset G) ∈ kerColours φ S :=
    fun n hnS hn => mem_filter.2 ⟨pair_mem_colours hnS, fun h1 => h1 n (hself n) hn⟩
  have hO' := h.two_mul_card_outColours hp hp2 hq2 S H hH hSH
  set O := outColours φ S
  set M := kerColours φ S
  have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (lt_of_le_of_ne hq.1.two_le hq2.symm : 2 < q)
  replace hO' : 2 * (O.card : ℚ) + 1 ≤ q := by exact_mod_cast hO'
  have hX : ∑ m ∈ M, F m ≤ 0 := sum_nonpos hneg
  have hsingle : ∀ m ∈ M, ∑ m ∈ M, F m ≤ F m := fun m hm => by
    rw [← add_sum_erase _ _ hm]
    have := sum_nonpos fun m' (hm' : m' ∈ M.erase m) => hneg m' (mem_of_mem_erase hm')
    linarith
  -- the given inequality, for each class outside the kernel
  have hline : ∀ c ∈ O, 2 * ∑ m ∈ M, F m + (q - 1) * F c ≤ 0 := by
    intro c hc
    obtain ⟨s, hsS, -, rfl⟩ := mem_colours.1 (outColours_subset hc)
    obtain ⟨n, n', hnS, hn, hnS', hn', α, β, hα, hβ, hαβ, h1⟩ :=
      hpair F hno s hsS (hO _ hc s (hself s))
    have h2 := mul_le_mul_of_nonneg_left
      (add_le_add (hsingle _ (hMmem n hnS hn)) (hsingle _ (hMmem n' hnS' hn'))) hα
    have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hαβ) hX
    have h4 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℚ) ≤ q - 1)
      ((add_le_add_left h2 (β * F {s, s⁻¹})).trans h1)
    refine nonpos_of_mul_nonpos_right (a := β) ?_ hβ
    linarith
  have h1 := sum_nonpos hline
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
  have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℚ) ≤ q - 1 - 2 * O.card) hX
  by_contra hpos
  have h3 := mul_pos (by linarith : (0 : ℚ) < q - 1)
    (by linarith : 0 < ∑ m ∈ M, F m + ∑ c ∈ O, F c)
  linarith

/-- **A step of the kernel with its conjugate, for each class of the line.** All the elements of `S`
outside the kernel lie in one subgroup of order `q`, `S` has one of them, and for each such `c` it
has some `n ≠ 1` of the kernel and `c * n * c⁻¹` or its inverse. Then `mulCayley S` has a fair
traversal. -/
theorem IsPQ.fair_of_conj (h : IsPQ p q φ) (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (S : Finset G) (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, φ s ≠ 1 → s ∈ H)
    (hout : ∃ s ∈ S, φ s ≠ 1)
    (hconj : ∀ c ∈ S, φ c ≠ 1 → ∃ n ∈ S, φ n = 1 ∧ n ≠ 1 ∧
      (c * n * c⁻¹ ∈ S ∨ (c * n * c⁻¹)⁻¹ ∈ S)) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hin : ∃ s ∈ S, φ s = 1 ∧ s ≠ 1 := by
    obtain ⟨c, hcS, hc⟩ := hout
    obtain ⟨n, hnS, hn, hn1, -⟩ := hconj c hcS hc
    exact ⟨n, hnS, hn, hn1⟩
  refine h.fair_of_pair_sums hp hp2 hq2 S H hH hSH hout hin fun F hno c hcS hc => ?_
  obtain ⟨n, hnS, hn, hn1, hn'S⟩ := hconj c hcS hc
  have hc1 : c ≠ 1 := fun h1 => hc (by rw [h1, map_one])
  have hnΓ : n ∈ steps (S : Set G) := ⟨hn1, Or.inl hnS⟩
  have hnΓ' : c * n * c⁻¹ ∈ steps (S : Set G) := ⟨by rwa [Ne, conj_eq_one_iff], hn'S⟩
  have hcΓ : c ∈ steps (S : Set G) := ⟨hc1, Or.inl hcS⟩
  have hcΓ' : c⁻¹ ∈ steps (S : Set G) := ⟨inv_ne_one.2 hc1, Or.inr (by rwa [inv_inv])⟩
  have hn' : φ (c * n * c⁻¹) = 1 := by
    rw [map_mul, map_mul, hn, mul_one, map_inv, mul_inv_cancel]
  obtain ⟨w, hw, hcnt⟩ := h.exists_path_snake hp hp2 hn hn1 hc hnΓ hnΓ' hcΓ hcΓ'
  have h1 := hno w hw
  have h2 : ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x =
      ((p - 1) / 2 : ℕ) * (F {n, n⁻¹} + F {c * n * c⁻¹, (c * n * c⁻¹)⁻¹}) +
        (p * (q - 1) : ℕ) * F {c, c⁻¹} := by
    rw [← sum_colours_mem S F (pair_mem_colours hnΓ), ← sum_colours_mem S F (pair_mem_colours hnΓ'),
      ← sum_colours_mem S F (pair_mem_colours hcΓ), ← sum_add_distrib, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [hcnt x (inv_mem_colour hx), Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul (p * (q - 1))]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    ring
  refine ⟨n, _, hnΓ, hn, hnΓ', hn', ((p - 1) / 2 : ℕ), (p * (q - 1) : ℕ), Nat.cast_nonneg _, ?_, ?_,
    h2 ▸ h1⟩
  · have := hq.1.two_le
    exact_mod_cast Nat.mul_pos hp.pos (by omega : 0 < q - 1)
  · rw [← Nat.cast_pred hq.1.pos]
    exact_mod_cast Nat.mul_le_mul_right _ (by omega : (p - 1) / 2 ≤ p)

end Line

/-- **A step of order `p` with its conjugate, for each element of order `q`.** Let `G` be a
non-abelian group of order `p q`, with `q < p` primes and `q ≠ 2`, and `S` a set that generates `G`.
If for every `c` in `S` of order `q` there is `n` in `S` of order `p` with `c * n * c⁻¹` or its
inverse in `S`, then `mulCayley S` has a nonempty list of Hamiltonian paths that use every edge the
same positive number of times. (The elements of order `p` are those other than `1` in the normal
subgroup, the elements of order `q` those outside it.) -/
theorem fair_order_pq_of_conj_all {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hconj : ∀ c ∈ S, orderOf c = q → ∃ n ∈ S, orderOf n = p ∧
      (c * n * c⁻¹ ∈ S ∨ (c * n * c⁻¹)⁻¹ ∈ S)) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  have := hq.two_le
  refine fair_order_pq_of_line hp hq hqp hq2 hG hnc S hS fun φ h H hH hSH hout _ =>
    h.fair_of_conj hp (by omega) hq2 S H hH hSH hout fun c hcS hc => ?_
  obtain ⟨n, hnS, hn, hn'⟩ := hconj c hcS
    (orderOf_eq_prime (h.pow_eq_one hc) fun h1 => hc (by rw [h1, map_one]))
  refine ⟨n, hnS, ?_, ?_, hn'⟩
  · by_contra h1
    have h2 := orderOf_dvd_of_pow_eq_one (h.pow_eq_one h1)
    rw [hn] at h2
    exact absurd (Nat.le_of_dvd hq.pos h2) (by omega)
  · rintro rfl
    rw [orderOf_one] at hn
    omega

/-- **A step of order `p` with its conjugate.** Let `G` be a non-abelian group of order `p q`, with
`q < p` primes and `q ≠ 2`, and `S` a set that generates `G`. Suppose that `S` has an element `n` of
order `p`, an element `c` of order `q`, and `c * n * c⁻¹` or its inverse, and no element but `1`,
`c`, `c⁻¹` in the subgroup of `c`. Then `mulCayley S` has a nonempty list of Hamiltonian paths that
use every edge the same positive number of times.

The last hypothesis is used only when the elements of order `q` of `S` all lie in the subgroup of
`c`; otherwise `fair_order_pq` applies. -/
theorem fair_order_pq_of_conj {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    {n c : G} (hnS : n ∈ S) (hn : orderOf n = p) (hcS : c ∈ S) (hc : orderOf c = q)
    (hconj : c * n * c⁻¹ ∈ S ∨ (c * n * c⁻¹)⁻¹ ∈ S)
    (hone : ∀ s ∈ S, s ∈ Subgroup.zpowers c → s = 1 ∨ s = c ∨ s = c⁻¹) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  by_cases hline : ∃ H : Subgroup G, Nat.card H = q ∧ ∀ s ∈ S, orderOf s = q → s ∈ H
  swap
  · exact fair_order_pq hp hq hqp hq2 hG hnc S hline
  obtain ⟨H, hH, hSH⟩ := hline
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hc
    exact hq.one_lt.ne hc
  have hHc : Subgroup.zpowers c = H := zpowers_eq_of_prime_card hH hq (hSH c hcS hc) hc1
  refine fair_order_pq_of_conj_all hp hq hqp hq2 hG hnc S hS fun s hs hsq => ?_
  rcases hone s hs (hHc ▸ hSH s hs hsq) with rfl | rfl | rfl
  · rw [orderOf_one] at hsq
    exact absurd hsq hq.one_lt.ne
  · exact ⟨n, hnS, hn, hconj⟩
  · -- for `c⁻¹` the pair is `c * n * c⁻¹` and `n`, or their inverses
    have hord : orderOf (c * n * c⁻¹) = p := by
      rw [← hn]; exact orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective n
    rcases hconj with h1 | h1
    · exact ⟨_, h1, hord, Or.inl (by convert hnS using 1; group)⟩
    · exact ⟨_, h1, by rw [orderOf_inv, hord], Or.inr (by convert hnS using 1; group)⟩

end FairOrderPQ
