module

public import MusicConjectures.Paths.FairCayleyAverage

/-!
# The colours of a generating set

The colours of a set `S` of generators are the pairs `{g, g⁻¹}` (`colours`): the classes of edges of
the Cayley graph `mulCayley S` that a fair traversal has to use equally often. This file has what
the proofs of fair traversals share:

* membership and sums over the colours (`mem_colours`, `sum_colours_mem`, `sum_card_colours`, …);
* `isCosetPath_translate`: any enumeration of the group with the right steps gives a Hamiltonian
  path from `1`;
* `fair_of_weights`: Hamiltonian paths with nonnegative rational weights that use every colour in
  proportion to its size give a fair traversal. It clears the denominators and averages over the
  left translations (`fair_of_cosetPaths`). `fair_of_hull` (`FairDihedral.lean`, weights from a
  polytope) and `fair_of_dual` (`FairCayleyDual.lean`, weights from Farkas' lemma) both end with it.

Ours (no source): the statements and the proofs.
-/

@[expose] public section

namespace FairCayley

open Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The colours `{g, g⁻¹}` of a set of generators, the identity left out. -/
def colours (S : Finset G) : Finset (Finset G) :=
  (S.filter (· ≠ 1)).image fun g => ({g, g⁻¹} : Finset G)

omit [Fintype G] in
theorem pair_eq_of_mem {g x : G} (hx : x ∈ ({g, g⁻¹} : Finset G)) :
    ({x, x⁻¹} : Finset G) = {g, g⁻¹} := by
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · rfl
  · rw [inv_inv, pair_comm]

omit [Fintype G] in
theorem mem_colours {S : Finset G} {c : Finset G} :
    c ∈ colours S ↔ ∃ g ∈ S, g ≠ 1 ∧ c = {g, g⁻¹} := by
  simp only [colours, mem_image, mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, h1⟩, rfl⟩; exact ⟨g, hg, h1, rfl⟩
  · rintro ⟨g, hg, h1, rfl⟩; exact ⟨g, ⟨hg, h1⟩, rfl⟩

omit [Fintype G] in
theorem colours_disjoint (S : Finset G) : Colours (colours S) := by
  intro c hc c' hc' hne
  obtain ⟨g, -, -, rfl⟩ := mem_colours.1 hc
  obtain ⟨g', -, -, rfl⟩ := mem_colours.1 hc'
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact hne ((pair_eq_of_mem hx).symm.trans (pair_eq_of_mem hx'))

omit [Fintype G] in
theorem one_notMem_colour {S : Finset G} {c : Finset G} (hc : c ∈ colours S) : (1 : G) ∉ c := by
  obtain ⟨g, -, hg, rfl⟩ := mem_colours.1 hc
  simp only [mem_insert, mem_singleton]
  rintro (h | h)
  · exact hg h.symm
  · exact hg (inv_eq_one.1 h.symm)

omit [Fintype G] in
theorem mem_steps_of_mem_colour {S : Finset G} {c : Finset G} (hc : c ∈ colours S) {x : G}
    (hx : x ∈ c) : x ∈ steps (S : Set G) := by
  refine ⟨fun h => one_notMem_colour hc (h ▸ hx), ?_⟩
  obtain ⟨g, hg, -, rfl⟩ := mem_colours.1 hc
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Or.inl hg
  · right; rw [inv_inv]; exact hg

omit [Fintype G] in
theorem card_colour {S : Finset G} {c : Finset G} (hc : c ∈ colours S) :
    1 ≤ c.card ∧ c.card ≤ 2 := by
  obtain ⟨g, -, -, rfl⟩ := mem_colours.1 hc
  exact ⟨card_pos.2 ⟨g, mem_insert_self _ _⟩, (card_insert_le _ _).trans (by simp)⟩

omit [Fintype G] in
theorem gen_colours (S : Finset G) : gen (colours S) = Subgroup.closure (S : Set G) := by
  apply le_antisymm
  · rw [gen, Subgroup.closure_le]
    intro x hx
    obtain ⟨c, hc, hx⟩ := mem_biUnion.1 (mem_coe.1 hx)
    obtain ⟨g, hg, -, rfl⟩ := mem_colours.1 hc
    simp only [id, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.subset_closure hg
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure hg)
  · rw [Subgroup.closure_le]
    intro g hg
    by_cases h1 : g = 1
    · rw [h1]; exact one_mem _
    · apply Subgroup.subset_closure
      rw [mem_coe, mem_biUnion]
      exact ⟨_, mem_colours.2 ⟨g, hg, h1, rfl⟩, mem_insert_self _ _⟩

omit [Fintype G] in
theorem inv_mem_colour {S : Finset G} {c : Finset G} (hc : c ∈ colours S) {x : G} :
    x⁻¹ ∈ c ↔ x ∈ c := by
  obtain ⟨g, -, -, rfl⟩ := mem_colours.1 hc
  simp only [mem_insert, mem_singleton, inv_eq_iff_eq_inv, inv_inv]
  exact or_comm

omit [Fintype G] in
/-- A colour is `{x, x⁻¹}` for each of its elements `x`. -/
theorem colour_eq {S : Finset G} {c : Finset G} (hc : c ∈ colours S) {x : G} (hx : x ∈ c) :
    c = {x, x⁻¹} := by
  obtain ⟨g, -, -, rfl⟩ := mem_colours.1 hc
  exact (pair_eq_of_mem hx).symm

omit [Fintype G] in
/-- The colour of a step. -/
theorem pair_mem_colours {S : Finset G} {g : G} (hg : g ∈ steps (S : Set G)) :
    ({g, g⁻¹} : Finset G) ∈ colours S := by
  rcases hg.2 with h | h
  · exact mem_colours.2 ⟨_, h, hg.1, rfl⟩
  · exact mem_colours.2 ⟨_, h, inv_ne_one.2 hg.1, by rw [inv_inv, pair_comm]⟩

omit [Fintype G] in
/-- The colours containing `g`: only `{g, g⁻¹}`. -/
theorem sum_colours_mem (S : Finset G) (F : Finset G → ℚ) {g : G}
    (hg : ({g, g⁻¹} : Finset G) ∈ colours S) :
    ∑ c ∈ colours S, (if g ∈ c then 1 else 0) * F c = F {g, g⁻¹} := by
  rw [sum_eq_single_of_mem _ hg]
  · simp
  · intro c hc hne
    have : g ∉ c := fun h => hne (by
      obtain ⟨x, -, -, rfl⟩ := mem_colours.1 hc
      exact (pair_eq_of_mem h).symm)
    simp [this]

omit [Fintype G] in
/-- The sum of a weighting `F` of the colours along a cycle or path that uses two colours. -/
theorem sum_colours_two (S : Finset G) (F : Finset G → ℚ) (g g' : G) (u v : ℚ) (m : Finset G → ℕ)
    (hg : ({g, g⁻¹} : Finset G) ∈ colours S) (hg' : ({g', g'⁻¹} : Finset G) ∈ colours S)
    (hm : ∀ x ∈ colours S,
      (m x : ℚ) = u * (if g ∈ x then 1 else 0) + v * (if g' ∈ x then 1 else 0)) :
    ∑ x ∈ colours S, (m x : ℚ) * F x = u * F {g, g⁻¹} + v * F {g', g'⁻¹} := by
  rw [← sum_colours_mem S F hg, ← sum_colours_mem S F hg', mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x hx => by rw [hm x hx]; ring

/-- A sum over the colours, each counted with its elements, is a sum over the steps. -/
theorem sum_card_colours (S : Finset G) (F : Finset G → ℚ)
    [DecidablePred (· ∈ steps (S : Set G))] :
    ∑ c ∈ colours S, (c.card : ℚ) * F c =
      ∑ g ∈ univ.filter (· ∈ steps (S : Set G)), F {g, g⁻¹} := by
  have h1 : univ.filter (· ∈ steps (S : Set G)) = (colours S).biUnion id := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, id]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨c, hc, hg⟩ => mem_steps_of_mem_colour hc hg⟩
    rcases h2 with h2 | h2
    · exact ⟨_, mem_colours.2 ⟨g, h2, h1, rfl⟩, mem_insert_self _ _⟩
    · exact ⟨_, mem_colours.2 ⟨_, h2, inv_ne_one.2 h1, rfl⟩, by simp⟩
  rw [h1, sum_biUnion (t := id) fun c hc c' hc' h => colours_disjoint S c hc c' hc' h]
  refine sum_congr rfl fun c hc => ?_
  rw [id, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun g hg => by rw [← colour_eq hc hg]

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

/-- A nonnegative rational times a multiple of its denominator is a natural number. -/
theorem exists_nat_eq_mul {q : ℚ} (hq : 0 ≤ q) {D : ℕ} (hD : q.den ∣ D) :
    ∃ m : ℕ, (m : ℚ) = q * D := by
  obtain ⟨t, ht⟩ := hD
  have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq
  refine ⟨q.num.toNat * t, ?_⟩
  have hc : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  rw [ht]
  push_cast
  rw [hc, ← Rat.mul_den_eq_num]
  ring

/-- **Fair traversals from weighted paths.** If Hamiltonian paths of `mulCayley S` have weights
`w ≥ 0` for which every colour `c` is used `α |c|` times, `α > 0`, then `mulCayley S` has a fair
traversal. -/
theorem fair_of_weights (S : Finset G) (hγ : ∃ γ ∈ S, γ ≠ 1) {J : Type*} [Fintype J]
    (p : J → ℕ → G) (hp : ∀ j, IsCosetPath (steps (S : Set G)) ⊤ (p j)) {w : J → ℚ}
    (hw : ∀ j, 0 ≤ w j) {α : ℚ} (hα : 0 < α)
    (h : ∀ c ∈ colours S, ∑ j, w j * cnt c (p j) (Fintype.card G - 1) = α * c.card) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  -- clear denominators
  set D := ∏ j, (w j).den with hD
  have hDpos : (0 : ℚ) < D := by exact_mod_cast prod_pos fun j _ => (w j).den_pos
  choose m hm using fun j => exists_nat_eq_mul (hw j) (dvd_prod_of_mem (fun j => (w j).den)
    (mem_univ j))
  rw [← hD] at hm
  have hval : ∀ c ∈ colours S, ((∑ j, m j * (cnt c (p j) (Fintype.card G - 1) *
      (3 - c.card)) : ℕ) : ℚ) = 2 * D * α := by
    intro c hc
    have h3 : ((3 - c.card : ℕ) : ℚ) * c.card = 2 := by
      obtain ⟨h1, h2⟩ := card_colour hc
      interval_cases c.card <;> norm_num
    push_cast
    simp only [hm]
    calc ∑ j, w j * D * (cnt c (p j) (Fintype.card G - 1) * ((3 - c.card : ℕ) : ℚ))
        = D * ((3 - c.card : ℕ) : ℚ) * ∑ j, w j * cnt c (p j) (Fintype.card G - 1) := by
          rw [mul_sum]; congr 1; ext; ring
      _ = 2 * D * α := by rw [h c hc]; linear_combination (D * α : ℚ) * h3
  obtain ⟨γ0, hγ0S, hγ01⟩ := hγ
  have hc0 : ({γ0, γ0⁻¹} : Finset G) ∈ colours S := mem_colours.2 ⟨γ0, hγ0S, hγ01, rfl⟩
  have hpos : (0 : ℚ) < 2 * D * α := by positivity
  rw [← hval _ hc0] at hpos
  refine fair_of_cosetPaths S p hp m _ (by exact_mod_cast hpos) ?_ fun γ hγS hγ1 => by
    exact_mod_cast (hval _ (mem_colours.2 ⟨γ, hγS, hγ1, rfl⟩)).trans (hval _ hc0).symm
  by_contra hj
  simp only [not_exists, not_lt, Nat.le_zero] at hj
  simp [hj] at hpos

end FairCayley
