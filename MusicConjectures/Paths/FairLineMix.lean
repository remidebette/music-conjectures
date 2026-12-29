module

public import MusicConjectures.Paths.FairOrderPQ

/-!
# One line outside the normal subgroup: the mixture

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`, "One line outside N" and "A
weaker target") for the non-abelian groups `G` of order `p q`, `q < p` odd primes, with normal
subgroup `N` of order `p`, when the elements of `S` outside `N` all lie in one subgroup of order `q`
(the *line*).

The paths that walk the cosets of `N` (`IsPQ.exists_path_ker`) use much of a class of `N` and little
of a class of the line. A fair traversal needs, for each class of `N` and each class of the line,
Hamiltonian paths of the other kind, whose share of the class of `N` is at most `2 / (q + 1)`.

* `IsPQ.fair_of_pairs`: such paths, given as an inequality for every weighting of the colours
  (`fair_of_dual`), make a fair traversal.
* `fair_order_pq_of_line`: a non-abelian group of order `p q` has fair traversals for every
  generating set as soon as it has them for those with one line.

`FairOrderThreePrime.lean` uses both with paths made from turning orders, and `FairFewSteps.lean`
with Hamiltonian cycles that have few edges in `N`.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairOrderPQ

open Finset FairCayley

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}

/-- **The mixture.** All the elements of `S` outside the kernel lie in one subgroup of order `q`,
and `S` has an element outside the kernel and one other than `1` in it. Suppose that for every
weighting `F` of the colours that is at most `0` along every Hamiltonian path, and all steps `n` in
the kernel and `c` outside it, `α F n + β F c ≤ 0` for some `α` and some `β > 0` with
`α (q - 1) ≤ 2 β` (for `α + β` positive: a share `α / (α + β)` of at most `2 / (q + 1)`). Then `mulCayley S` has a fair traversal. -/
theorem IsPQ.fair_of_pairs {φ : G →* Multiplicative (ZMod q)} [hq : Fact q.Prime] (h : IsPQ p q φ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (S : Finset G)
    (H : Subgroup G) (hH : Nat.card H = q) (hSH : ∀ s ∈ S, φ s ≠ 1 → s ∈ H)
    (hout : ∃ s ∈ S, φ s ≠ 1) (hin : ∃ s ∈ S, φ s = 1 ∧ s ≠ 1)
    (hpair : ∀ F : Finset G → ℚ, (∀ w, IsCosetPath (steps (S : Set G)) ⊤ w →
      ∑ x ∈ colours S, (cnt x w (Fintype.card G - 1) : ℚ) * F x ≤ 0) →
      ∀ n c, n ∈ steps (S : Set G) → φ n = 1 → c ∈ steps (S : Set G) → φ c ≠ 1 →
        ∃ α β : ℚ, 0 < β ∧ α * (q - 1) ≤ 2 * β ∧ α * F {n, n⁻¹} + β * F {c, c⁻¹} ≤ 0) :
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
  -- the colours in the kernel and outside it
  have hO1 : 1 ≤ (outColours φ S).card := card_pos.2 ⟨_, pair_mem_outColours hs0S hs0⟩
  have hM1 : 1 ≤ (kerColours φ S).card := card_pos.2 ⟨_, pair_mem_kerColours hn0S hn01 hn0⟩
  have hMcard := h.card_kerColours (S := S) hp hp2 hq2
  have i1 := h.sum_ker_nonpos hp hno
  rw [h.sum_card_mul hp hp2 hq2] at hF
  have hOS : outColours φ S ⊆ colours S := outColours_subset
  have hMS : kerColours φ S ⊆ colours S := kerColours_subset
  have hO : ∀ c ∈ outColours φ S, ∀ x ∈ c, φ x ≠ 1 := fun c hc x hx => map_ne_one_of_mem hc hx
  have hM : ∀ c ∈ kerColours φ S, ∀ x ∈ c, φ x = 1 := fun c hc x hx => map_eq_one_of_mem hc hx
  set O := outColours φ S
  set M := kerColours φ S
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
  have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (lt_of_le_of_ne hq.1.two_le hq2.symm : 2 < q)
  have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast (lt_of_le_of_ne hp.two_le hp2.symm : 2 < p)
  have hK : (6 : ℚ) ≤ q * (p - 1) := by nlinarith
  -- one inequality for all pairs, between the given one and that of the cosets of the kernel
  have hline : ∀ m ∈ M, ∀ c ∈ O, (2 : ℚ) * F m + (q - 1) * F c ≤ 0 := by
    intro m hm c hc
    obtain ⟨n, -, -, rfl⟩ := mem_colours.1 (hMS hm)
    obtain ⟨s, -, -, rfl⟩ := mem_colours.1 (hOS hc)
    have hnS := mem_steps_of_mem_colour (hMS hm) (hself n)
    have hsS := mem_steps_of_mem_colour (hOS hc) (hself s)
    have hn := hM _ hm n (hself n)
    have hs := hO _ hc s (hself s)
    obtain ⟨α, β, hβ, hαβ, h1⟩ := hpair F hno n s hnS hn hsS hs
    have h2 := h.path_ker_nonpos hp hno hnS hn hsS hs
    have ht : 0 < q * (p - 1) * β - (q - 1) * α := by nlinarith
    have h3 : (0 : ℚ) ≤ (q - 1) * (q * (p - 1) - 2) := mul_nonneg (by linarith) (by linarith)
    have h4 := mul_nonpos_of_nonneg_of_nonpos h3 h1
    have h5 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * β - α * (q - 1)) h2
    refine nonpos_of_mul_nonpos_right (a := q * (p - 1) * β - (q - 1) * α) ?_ ht
    calc _ = (q - 1) * (q * (p - 1) - 2) * (α * F {n, n⁻¹} + β * F {s, s⁻¹}) +
          (2 * β - α * (q - 1)) * (q * (p - 1) * F {n, n⁻¹} + (q - 1) * F {s, s⁻¹}) := by ring
      _ ≤ 0 := add_nonpos h4 h5
  have i2 := sum_pairs_nonpos hline
  set X := ∑ m ∈ M, F m
  set Y := ∑ c ∈ O, F c
  have hM' : 2 * (M.card : ℚ) + 1 ≤ p := by exact_mod_cast hMcard
  have hO' : 2 * (O.card : ℚ) + 1 ≤ q := by exact_mod_cast hOcard
  have hM1' : (1 : ℚ) ≤ M.card := by exact_mod_cast hM1
  have hO1' : (1 : ℚ) ≤ O.card := by exact_mod_cast hO1
  -- the weights of the mixture
  have hU : (0 : ℚ) ≤ M.card * (q - 1) - 2 * O.card := by nlinarith
  have hV : (0 : ℚ) ≤ O.card * (q * (p - 1)) - M.card * (q - 1) := by
    have h1 : (M.card : ℚ) * (q - 1) ≤ (p - 1) * q := by
      apply mul_le_mul <;> linarith
    have h2 : 1 * (q * (p - 1) : ℚ) ≤ O.card * (q * (p - 1)) :=
      mul_le_mul_of_nonneg_right hO1' (by linarith)
    linarith
  have hpos : (0 : ℚ) < O.card * M.card * (q - 1) * (q * (p - 1) - 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have h1 := mul_pos hpos (by linarith : 0 < X + Y)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hU i1
  have h3 := mul_nonpos_of_nonneg_of_nonpos hV i2
  refine absurd (add_nonpos h2 h3) (not_le.2 (h1.trans_eq ?_))
  ring

/-- **Every generating set, given those with one line.** Let `G` be a non-abelian group of order
`p q`, with `q < p` primes and `q ≠ 2`, and `S` a set that generates `G`. If the statement holds when
the elements of `S` outside the normal subgroup lie in one subgroup of order `q` (there is then one
of them, and one other than `1` in the normal subgroup), it holds for `S`. -/
theorem fair_order_pq_of_line {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hq2 : q ≠ 2) (hG : Fintype.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hline : ∀ φ : G →* Multiplicative (ZMod q), IsPQ p q φ → ∀ H : Subgroup G, Nat.card H = q →
      (∀ s ∈ S, φ s ≠ 1 → s ∈ H) → (∃ s ∈ S, φ s ≠ 1) → (∃ s ∈ S, φ s = 1 ∧ s ≠ 1) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
        (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
            (univ.filter fun i => e ∈ (P i).edges).card = k) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  have hq' : Fact q.Prime := ⟨hq⟩
  obtain ⟨φ, h⟩ := exists_isPQ hp hqp hG hnc
  have hq1 := hq.two_le
  have hp2 : p ≠ 2 := by omega
  by_cases hH : ∃ H : Subgroup G, Nat.card H = q ∧ ∀ s ∈ S, φ s ≠ 1 → s ∈ H
  · obtain ⟨H, hH, hSH⟩ := hH
    -- a subgroup that contains `S` has order `p q`
    have hcard : ∀ K : Subgroup G, (∀ s ∈ S, s ∈ K) → Nat.card K = p * q := by
      intro K hK
      have h1 : K = ⊤ := top_le_iff.1 (hS ▸ (Subgroup.closure_le K).2 fun s hs => hK s hs)
      rw [h1, Subgroup.card_top, Nat.card_eq_fintype_card, hG]
    refine hline φ h H hH hSH ?_ ?_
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
  · exact h.fair hp hp2 hq2 S hH

end FairOrderPQ
