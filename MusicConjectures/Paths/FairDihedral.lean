module

public import MusicConjectures.Paths.FairDihedralPaths
public import MusicConjectures.Paths.FairDihedralMix
public import KnownResults.Combinatorics.Polymatroid.GreedyVertices
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Defs
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.LinearCombination.Lemmas
public import Mathlib.Tactic.Ring.RingNF
public import MusicConjectures.Paths.FairCayley
public import MusicConjectures.Paths.FairCayleyAverage
public import MusicConjectures.Paths.FairCayleyPaths

/-!
# Every connected Cayley graph of a dihedral group has a fair traversal

Gillibert's question (`notes/problems/gillibert-fair-traversal.md`) for the dihedral groups:
for every generating set `S` of Mathlib's `DihedralGroup n` without the identity, the Cayley
graph `mulCayley S` has a nonempty list of Hamiltonian paths using every edge equally often
(`fair_dihedral`), in the shape of the site's target, as in `fair_moves`.

The proof is the one of the note, step 3 ("Every dihedral Cayley graph"): the target point
`x = α |c|` of the base polytope of `rank` is split as `λ P + (1 − λ) Q`, with `P` tight on the
rotation colours and `Q` tight on the reflection colours (weights in `FairDihedralMix`); each is
a convex combination of greedy vertices of orderings with the rotations first, or the
reflections first (`BasePolytope.mem_convexHull_first_of_split`), which have nested coset paths
(`FairDihedralPaths`); the translates of those paths, with multiplicities, use every edge equally
often (`fair_of_cosetPaths`). The nested paths and the averaging follow G5 and G8 of
[lnv-louis/math](https://github.com/lnv-louis/math) (`programs/gillibert/RESULTS.md`,
AI-written, not checked by us); the polytope is Edmonds' (1970).

Ours (no source): the statements in Lean and the proofs.
-/

@[expose] public section

namespace FairCayley

open Finset BasePolytope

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

/-- **Fair traversals from greedy vertices.** If the point `α |c|` (`α > 0`) is a convex
combination of greedy vertices of orderings of the colours of `S` that have nested coset paths,
and `S` generates `G`, then `mulCayley S` has a fair traversal. -/
theorem fair_of_hull (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hγ : ∃ γ ∈ S, γ ≠ 1) {α : ℚ} (hα : 0 < α) (V : Set (Finset G → ℚ))
    (hV : ∀ v ∈ V, ∃ σ : List (Finset G), σ.toFinset = colours S ∧ greedy rank σ = v ∧
      ∃ p, Nested (steps (S : Set G)) (colours S) σ p)
    {x : Finset G → ℚ} (hxc : ∀ c ∈ colours S, x c = α * c.card) (hx : x ∈ convexHull ℚ V) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → G)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set G)).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set G)).edgeSet,
          (univ.filter fun i => e ∈ (P i).edges).card = k := by
  obtain ⟨ι, _, w, z, hw0, hw1, hzV, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hx
  choose σ hσC hσv p hp using fun i => hV (z i) (hzV i)
  have hgen : ∀ i, gen (σ i).toFinset = ⊤ := fun i => by rw [hσC, gen_colours, hS]
  have hpT : ∀ i, IsCosetPath (steps (S : Set G)) ⊤ (p i) := fun i => by
    have := (hp i).path; rwa [hgen i] at this
  have hcnt : ∀ i, ∀ c ∈ colours S, (cnt c (p i) (Fintype.card G - 1) : ℚ) = z i c := by
    intro i c hc
    have := (hp i).count c hc
    rw [hgen i, card_top, hσv i] at this
    have hG : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    rw [mul_comm] at this
    exact mul_left_cancel₀ hG.ne' this
  -- clear denominators
  set D := ∏ i, (w i).den with hD
  have hDpos : 0 < D := prod_pos fun i _ => (w i).den_pos
  choose m hm using fun i => exists_nat_eq_mul (hw0 i) (dvd_prod_of_mem (fun i => (w i).den)
    (mem_univ i))
  rw [← hD] at hm
  have hval : ∀ c ∈ colours S, ((∑ i, m i * (cnt c (p i) (Fintype.card G - 1) *
      (3 - c.card)) : ℕ) : ℚ) = 2 * D * α := by
    intro c hc
    have hx' := congrFun hsum c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx'
    have h3 : ((3 - c.card : ℕ) : ℚ) * c.card = 2 := by
      obtain ⟨h1, h2⟩ := card_colour hc
      interval_cases c.card <;> norm_num
    push_cast
    simp only [hm, hcnt _ c hc]
    calc ∑ i, w i * D * (z i c * ((3 - c.card : ℕ) : ℚ))
        = D * ((3 - c.card : ℕ) : ℚ) * ∑ i, w i * z i c := by rw [mul_sum]; congr 1; ext; ring
      _ = 2 * D * α := by rw [hx', hxc c hc]; linear_combination (D * α : ℚ) * h3
  obtain ⟨γ0, hγ0S, hγ01⟩ := hγ
  have hc0 : ({γ0, γ0⁻¹} : Finset G) ∈ colours S := mem_colours.2 ⟨γ0, hγ0S, hγ01, rfl⟩
  have hj : ∃ j, 0 < m j := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have : ∀ i, w i = 0 := fun i => by
      have h0 : ((m i : ℕ) : ℚ) = 0 := by rw [Nat.le_zero.1 (h i)]; simp
      rw [hm] at h0
      have : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
      exact (mul_eq_zero.1 h0).resolve_right this
    simp [this] at hw1
  refine fair_of_cosetPaths S p hpT m (∑ i, m i * (cnt {γ0, γ0⁻¹} (p i) (Fintype.card G - 1) *
    (3 - ({γ0, γ0⁻¹} : Finset G).card))) ?_ hj (fun γ hγS hγ1 => ?_)
  · have := hval _ hc0
    have hpos : (0 : ℚ) < 2 * D * α := by
      have : (0 : ℚ) < D := by exact_mod_cast hDpos
      positivity
    rw [← this] at hpos
    exact_mod_cast hpos
  · have hc : ({γ, γ⁻¹} : Finset G) ∈ colours S := mem_colours.2 ⟨γ, hγS, hγ1, rfl⟩
    exact_mod_cast (hval _ hc).trans (hval _ hc0).symm

end FairCayley

namespace FairCayley

open Finset BasePolytope

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Adding an involution `s` at most doubles a subgroup, when it or `⟨s⟩` is normal. -/
theorem card_sup_zpowers_le {H : Subgroup G} {s : G} (hs : s * s = 1)
    (hN : (Subgroup.zpowers s).Normal ∨ H.Normal) :
    Nat.card (H ⊔ Subgroup.zpowers s : Subgroup G) ≤ 2 * Nat.card H := by
  obtain ⟨q, hq, -, -, -, hmin⟩ := cosets_distinct H s hN (fun i => s ^ i)
    (fun i => by rw [inv_mul_cancel]; exact one_mem _)
  rw [← hq]
  have : q ≤ 2 := by
    by_contra h
    exact hmin 2 (by omega) (by omega) (by rw [pow_two, hs]; exact one_mem _)
  exact Nat.mul_le_mul_right _ this

omit [DecidableEq G] in
theorem card_le_card_group' (H : Subgroup G) : (Nat.card H : ℚ) ≤ Fintype.card G := by
  rw [← Nat.card_eq_fintype_card]; exact_mod_cast Subgroup.card_le_card_group H

theorem rank_eq (A : Finset (Finset G)) :
    rank A = (Fintype.card G : ℚ) - Fintype.card G / Nat.card (gen A) := rfl

theorem rank_mono' : ∀ A B : Finset (Finset G), A ⊆ B → rank A ≤ rank B :=
  fun _ _ h => rank_mono h

variable {ι : Type*} [DecidableEq ι]

theorem greedy_nonneg {f : Finset ι → ℚ} (hf : ∀ A B, A ⊆ B → f A ≤ f B) (l : List ι) (x : ι) :
    0 ≤ greedy f l x := by
  induction l generalizing f with
  | nil => simp [greedy]
  | cons a l ih =>
    simp only [greedy, Pi.add_apply]
    apply add_nonneg
    · rw [Pi.single_apply]
      split_ifs
      · exact sub_nonneg.2 (hf _ _ (empty_subset _))
      · exact le_rfl
    · exact ih (fun A B h => by
        simp only [contract]; exact hf _ _ (union_subset_union (Subset.refl _) h))

theorem contract_mono {f : Finset ι → ℚ} (hf : ∀ A B, A ⊆ B → f A ≤ f B) (C : Finset ι) :
    ∀ A B, A ⊆ B → contract f C A ≤ contract f C B :=
  fun _ _ h => hf _ _ (union_subset_union (Subset.refl _) h)

theorem greedy_mid (f : Finset ι → ℚ) {l₁ l₂ : List ι} {a : ι} (h : (l₁ ++ a :: l₂).Nodup) :
    greedy f (l₁ ++ a :: l₂) a = f (l₁.toFinset ∪ {a}) - f l₁.toFinset := by
  have ha1 : a ∉ l₁ := fun h' => (List.nodup_append.1 h).2.2 _ h' _ (by simp) rfl
  have ha2 : a ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 h).2.1).1
  rw [greedy_append, Pi.add_apply, greedy_apply_of_notMem _ ha1, zero_add]
  simp only [greedy, Pi.add_apply, Pi.single_eq_same, greedy_apply_of_notMem _ ha2, add_zero,
    contract, union_empty]

omit [DecidableEq ι] in
theorem isBase_congr {f : Finset ι → ℚ} {E : Finset ι} {y y' : ι → ℚ}
    (h : ∀ c ∈ E, y c = y' c) (hy : IsBase f E y) : IsBase f E y' := by
  refine ⟨fun A hA => ?_, ?_⟩
  · rw [← sum_congr rfl fun c hc => h c (hA hc)]; exact hy.1 A hA
  · rw [← sum_congr rfl h]; exact hy.2

end FairCayley

namespace FairDihedral

open DihedralGroup FairCayley Finset BasePolytope

variable {n : ℕ} [NeZero n]

/-- Rotations, as a boolean. -/
def isRotB : DihedralGroup n → Bool
  | r _ => true
  | sr _ => false

omit [NeZero n] in
theorem isRot_mul_of_not {x y : DihedralGroup n} (hx : ¬ IsRot x) (hy : ¬ IsRot y) :
    IsRot (x * y) := by
  rcases x with a | a
  · exact absurd trivial hx
  rcases y with b | b
  · exact absurd trivial hy
  rw [sr_mul_sr]; trivial

/-- **A subgroup containing `p` reflections has at least `2 p` elements.** -/
theorem two_mul_card_le (X : Subgroup (DihedralGroup n)) (B : Finset (DihedralGroup n))
    (hB : ∀ x ∈ B, ¬ IsRot x) (hBX : ∀ x ∈ B, x ∈ X) : 2 * B.card ≤ Nat.card X := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  have hdisj : Disjoint B (B.image (· * s)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    exact hB _ hx (isRot_mul_of_not (hB y hy) (hB s hs))
  have hsub : ((B ∪ B.image (· * s) : Finset _) : Set (DihedralGroup n)) ⊆ (X : Set _) := by
    intro x hx
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx
    · exact hBX x hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact X.mul_mem (hBX y hy) (hBX s hs)
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, card_union_of_disjoint hdisj,
    card_image_of_injective _ (mul_left_injective s)] at this
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  omega

variable (S : Finset (DihedralGroup n))

/-- The rotation colours of `S`. -/
def rotColours : Finset (Finset (DihedralGroup n)) :=
  (colours S).filter fun c => ∃ x ∈ c, isRotB x = true

omit [NeZero n] in
theorem colour_cases {c : Finset (DihedralGroup n)} (hc : c ∈ colours S) :
    (∃ k, c = {r k, (r k)⁻¹} ∧ r k ∈ S) ∨ (∃ b, c = {sr b} ∧ sr b ∈ S) := by
  obtain ⟨g, hg, -, rfl⟩ := mem_colours.1 hc
  rcases g with k | b
  · exact Or.inl ⟨k, rfl, hg⟩
  · right
    refine ⟨b, ?_, hg⟩
    rw [inv_sr]; exact insert_eq_of_mem (mem_singleton_self _)

omit [NeZero n] in
theorem rotColours_subset : rotColours S ⊆ colours S := filter_subset _ _

omit [NeZero n] in
theorem rot_of_mem {c : Finset (DihedralGroup n)} (hc : c ∈ rotColours S) :
    RotColour (steps (S : Set _)) (colours S) c ∧ ∀ x ∈ c, IsRot x := by
  obtain ⟨hcC, x, hx, hxr⟩ := mem_filter.1 hc
  rcases colour_cases S hcC with ⟨k, rfl, -⟩ | ⟨b, rfl, -⟩
  · refine ⟨⟨hcC, k, rfl, mem_steps_of_mem_colour hcC (mem_insert_self _ _),
      mem_steps_of_mem_colour hcC (by simp)⟩, ?_⟩
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · trivial
    · rw [inv_r]; trivial
  · rw [mem_singleton] at hx; subst hx; simp [isRotB] at hxr

omit [NeZero n] in
theorem refl_of_mem {c : Finset (DihedralGroup n)} (hc : c ∈ colours S \ rotColours S) :
    ReflColour (steps (S : Set _)) (colours S) c ∧ c.card = 1 ∧ ∀ x ∈ c, ¬ IsRot x := by
  obtain ⟨hcC, hnot⟩ := mem_sdiff.1 hc
  rcases colour_cases S hcC with ⟨k, rfl, -⟩ | ⟨b, rfl, -⟩
  · exact absurd (mem_filter.2 ⟨hcC, r k, mem_insert_self _ _, rfl⟩) hnot
  · refine ⟨⟨hcC, b, ?_, mem_steps_of_mem_colour hcC (mem_singleton_self _)⟩, card_singleton _,
      ?_⟩
    · rw [inv_sr]; exact (insert_eq_of_mem (mem_singleton_self _)).symm
    · intro y hy; rw [mem_singleton] at hy; subst hy; exact id

omit [NeZero n] in
theorem gen_rotColours_le : gen (rotColours S) ≤ rot n := by
  rw [gen, Subgroup.closure_le]
  intro x hx
  obtain ⟨c, hc, hx⟩ := mem_biUnion.1 (mem_coe.1 hx)
  exact mem_rot_iff.2 ((rot_of_mem S hc).2 x hx)

/-- At most one rotation colour has a single element (the half turn). -/
theorem rot_card_one_unique {c c' : Finset (DihedralGroup n)} (hc : c ∈ rotColours S)
    (hc' : c' ∈ rotColours S) (h1 : c.card = 1) (h1' : c'.card = 1) : c = c' := by
  have key : ∀ c ∈ rotColours S, c.card = 1 → ∃ k : ZMod n, c = {r k, (r k)⁻¹} ∧
      2 * k.val = n := by
    intro c hc h1
    obtain ⟨hcC, -⟩ := mem_filter.1 hc
    obtain ⟨g, -, hg1, rfl⟩ := mem_colours.1 hcC
    have hgg : g = g⁻¹ := by
      by_contra hne
      rw [card_pair hne] at h1; exact absurd h1 (by norm_num)
    rcases g with k | b
    · refine ⟨k, rfl, ?_⟩
      rw [inv_r] at hgg
      have hk : k = -k := r.inj hgg
      have hk0 : k ≠ 0 := fun h => hg1 (by rw [h, ← one_def])
      have hsum : (k + k).val = 0 := by
        rw [show k + k = 0 by linear_combination hk, ZMod.val_zero]
      rw [ZMod.val_add] at hsum
      have hv0 : k.val ≠ 0 := fun h => hk0 ((ZMod.val_eq_zero k).1 h)
      have hvn : k.val < n := ZMod.val_lt k
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hsum
      have hj2 : j < 2 := by
        by_contra hj2
        have : n * 2 ≤ n * j := Nat.mul_le_mul_left n (by omega)
        omega
      interval_cases j <;> omega
    · exact absurd (mem_filter.1 hc).2 (by simp [isRotB, inv_sr])
  obtain ⟨k, rfl, hk⟩ := key c hc h1
  obtain ⟨k', rfl, hk'⟩ := key c' hc' h1'
  have : k = k' := ZMod.val_injective n (by omega)
  rw [this]

omit [NeZero n] in
theorem card_biUnion_colours {A : Finset (Finset (DihedralGroup n))} (hA : A ⊆ colours S) :
    (A.biUnion id).card = ∑ c ∈ A, c.card := by
  rw [card_biUnion]
  · rfl
  · intro x hx y hy hxy
    exact colours_disjoint S x (hA hx) y (hA hy) hxy

omit [NeZero n] in
theorem one_le_card {c : Finset (DihedralGroup n)} (hc : c ∈ colours S) : 1 ≤ c.card :=
  (card_colour hc).1

theorem card_pos_N : (0 : ℚ) < Fintype.card (DihedralGroup n) := by
  exact_mod_cast Fintype.card_pos

/-- **The reflections-first point is in its polytope** (the base polytope of the rank on the
reflection colours). -/
theorem baseS {lm a α : ℚ} (u : Finset (DihedralGroup n) → ℚ) (hlm0 : 0 ≤ lm) (hlm1 : lm < 1)
    (e2 : lm * (a - 1) + (1 - lm) * ((Fintype.card (DihedralGroup n) : ℚ) -
      Fintype.card (DihedralGroup n) / Nat.card (gen (colours S \ rotColours S))) =
      α * (colours S \ rotColours S).card)
    (hlma : lm * a ≤ α) (hu0 : ∀ c, 0 ≤ u c)
    (huS : ∑ c ∈ colours S \ rotColours S, u c = a - 1)
    (hu1 : 2 ≤ (colours S \ rotColours S).card → ∀ c ∈ colours S \ rotColours S,
      u c ≤ (a - 1) / 2) :
    IsBase rank (colours S \ rotColours S) (fun c => (α - lm * u c) / (1 - lm)) := by
  set E := colours S \ rotColours S with hE
  set N : ℚ := (Fintype.card (DihedralGroup n) : ℚ) with hN
  set d : ℚ := N / Nat.card (gen E) with hd
  have hNpos : 0 < N := card_pos_N
  have h1lm : 0 < 1 - lm := by linarith
  have hdpos : 0 ≤ d := div_nonneg hNpos.le (Nat.cast_nonneg _)
  have hsumT : ∀ T ⊆ E, ∑ c ∈ T, (α - lm * u c) / (1 - lm) =
      (α * T.card - lm * ∑ c ∈ T, u c) / (1 - lm) := by
    intro T _
    rw [← sum_div, sum_sub_distrib, sum_const, ← mul_sum, nsmul_eq_mul, mul_comm]
  have htot : ∑ c ∈ E, (α - lm * u c) / (1 - lm) = N - d := by
    rw [hsumT E (Subset.refl _), huS, div_eq_iff h1lm.ne']
    linear_combination -e2
  refine ⟨fun A hA => ?_, by rw [htot, rank_empty, sub_zero]; rfl⟩
  rw [rank_empty, sub_zero]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [rank_empty]
  by_cases hAE : A = E
  · rw [hAE, htot]; rfl
  have hTne : (E \ A).Nonempty := sdiff_nonempty.2 fun h => hAE (Subset.antisymm hA h)
  have hsplit := sum_sdiff hA (f := fun c => (α - lm * u c) / (1 - lm))
  have hEC : E ⊆ colours S := sdiff_subset
  -- the subgroup of `A` has at least `2 |A|` elements
  have hgA : 2 * A.card ≤ Nat.card (gen A) := by
    have h := two_mul_card_le (gen A) (A.biUnion id) (fun x hx => by
        obtain ⟨c, hc, hx⟩ := mem_biUnion.1 hx
        exact (refl_of_mem S (hA hc)).2.2 x hx)
      (fun x hx => Subgroup.subset_closure (mem_coe.2 hx))
    rw [card_biUnion_colours S (hA.trans hEC),
      sum_congr rfl fun c hc => (refl_of_mem S (hA hc)).2.1, sum_const, smul_eq_mul,
      mul_one] at h
    exact h
  have hgApos : (0 : ℚ) < Nat.card (gen A) := by exact_mod_cast Nat.card_pos
  have hcardT : ((E \ A).card : ℚ) = E.card - A.card := by
    rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA)]
  have hp : (1 : ℚ) ≤ A.card := by exact_mod_cast hAne.card_pos
  have huT0 : 0 ≤ ∑ c ∈ E \ A, u c := sum_nonneg fun c _ => hu0 c
  have huTS : ∑ c ∈ E \ A, u c ≤ a - 1 := by
    rw [← huS]; exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun c _ _ => hu0 c
  have hcase : (2 ≤ (E.card : ℚ) - A.card ∧ 0 ≤ ∑ c ∈ E \ A, u c ∧ ∑ c ∈ E \ A, u c ≤ a - 1) ∨
      ((E.card : ℚ) - A.card = 1 ∧ 0 ≤ ∑ c ∈ E \ A, u c ∧ ∑ c ∈ E \ A, u c ≤ (a - 1) / 2) := by
    rcases Nat.lt_or_ge (E \ A).card 2 with h2 | h2
    · have h1 : (E \ A).card = 1 := by have := hTne.card_pos; omega
      obtain ⟨c, hc⟩ := card_eq_one.1 h1
      right
      refine ⟨by rw [← hcardT, h1]; norm_num, huT0, ?_⟩
      have hcE : c ∈ E := (mem_sdiff.1 (hc ▸ mem_singleton_self c : c ∈ E \ A)).1
      rw [hc, sum_singleton]
      apply hu1 _ c hcE
      have : (E \ A).card + A.card = E.card := card_sdiff_add_card_eq_card hA
      have := hAne.card_pos
      omega
    · left
      refine ⟨?_, huT0, huTS⟩
      rw [← hcardT]; exact_mod_cast h2
  have ineq := ineqS (N := N) (d := d) (a := a) (l := (E.card : ℚ)) (α := α) (lm := lm)
    (p := (A.card : ℚ)) (gA := (Nat.card (gen A) : ℚ)) hlm0 hlm1 e2 hlma hdpos hp
    (by exact_mod_cast hgA) hNpos.le hcase
  have hQT : N / Nat.card (gen A) - d ≤ ∑ c ∈ E \ A, (α - lm * u c) / (1 - lm) := by
    rw [hsumT _ sdiff_subset, le_div_iff₀ h1lm, hcardT]
    have : (1 - lm) * N / Nat.card (gen A) = N / Nat.card (gen A) * (1 - lm) := by ring
    nlinarith [ineq]
  rw [rank_eq]
  linarith

/-- **The rotations-first point is in its polytope** (the base polytope of the rank on the
rotation colours). -/
theorem baseR {lm α : ℚ} (W : Finset (DihedralGroup n) → ℚ) (hlm0 : 0 < lm) (hlm1 : lm < 1)
    (e1 : lm * ((Fintype.card (DihedralGroup n) : ℚ) -
        Fintype.card (DihedralGroup n) / Nat.card (gen (rotColours S))) +
      (1 - lm) * ((Fintype.card (DihedralGroup n) : ℚ) /
        Nat.card (gen (colours S \ rotColours S)) - 1) =
      α * ∑ c ∈ rotColours S, (c.card : ℚ))
    (hlma : lm * ((Fintype.card (DihedralGroup n) : ℚ) / Nat.card (gen (rotColours S))) ≤ α)
    (hlmd : (1 - lm) * ((Fintype.card (DihedralGroup n) : ℚ) /
        Nat.card (gen (colours S \ rotColours S))) ≤ α)
    (hW0 : ∀ c, 0 ≤ W c)
    (hWR : ∑ c ∈ rotColours S, W c = (Fintype.card (DihedralGroup n) : ℚ) /
        Nat.card (gen (colours S \ rotColours S)) - 1)
    (hWz : ∀ c ∈ rotColours S, c.card = 1 → W c = 0 ∨ (W c = 1 ∧
      2 * Nat.card (gen ((rotColours S).erase c)) = Nat.card (gen (rotColours S)) ∧
      (2 : ℚ) ≤ (Fintype.card (DihedralGroup n) : ℚ) /
        Nat.card (gen (colours S \ rotColours S)))) :
    IsBase rank (rotColours S) (fun c => (α * c.card - (1 - lm) * W c) / lm) := by
  set R := rotColours S with hR
  set N : ℚ := (Fintype.card (DihedralGroup n) : ℚ) with hN
  set m : ℚ := (Nat.card (gen R) : ℚ) with hm
  set a : ℚ := N / m with ha
  set d : ℚ := N / Nat.card (gen (colours S \ R)) with hd
  set dR := ∑ c ∈ R, (c.card : ℚ) with hdR
  have hNpos : 0 < N := card_pos_N
  have hmpos : 0 < m := by rw [hm]; exact_mod_cast Nat.card_pos
  have hRC : R ⊆ colours S := rotColours_subset S
  have hsumT : ∀ T ⊆ R, ∑ c ∈ T, (α * c.card - (1 - lm) * W c) / lm =
      (α * ∑ c ∈ T, (c.card : ℚ) - (1 - lm) * ∑ c ∈ T, W c) / lm := by
    intro T _
    rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have htot : ∑ c ∈ R, (α * c.card - (1 - lm) * W c) / lm = N - a := by
    rw [hsumT R (Subset.refl _), hWR, div_eq_iff hlm0.ne']
    linear_combination -e1
  refine ⟨fun A hA => ?_, by rw [htot, rank_empty, sub_zero]; rfl⟩
  rw [rank_empty, sub_zero]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [rank_empty]
  by_cases hAR : A = R
  · rw [hAR, htot]; rfl
  have hTne : (R \ A).Nonempty := sdiff_nonempty.2 fun h => hAR (Subset.antisymm hA h)
  have hsplit := sum_sdiff hA (f := fun c => (α * c.card - (1 - lm) * W c) / lm)
  have hsplitC := sum_sdiff hA (f := fun c => (c.card : ℚ))
  set p := ∑ c ∈ A, (c.card : ℚ) with hp
  have hcard1 : ∀ c ∈ R, (1 : ℚ) ≤ c.card := fun c hc => by exact_mod_cast one_le_card S (hRC hc)
  have hp1 : 1 ≤ p := by
    obtain ⟨c, hc⟩ := hAne
    calc (1 : ℚ) ≤ c.card := hcard1 c (hA hc)
      _ ≤ p := single_le_sum (fun c hc => (Nat.cast_nonneg _)) hc
  have hgA : p + 1 ≤ Nat.card (gen A) := by
    have h := card_biUnion_lt_card_gen A fun c hc => one_notMem_colour (hRC (hA hc))
    rw [card_biUnion_colours S (hA.trans hRC)] at h
    rw [hp]; exact_mod_cast h
  have hm2 : 2 ≤ m := by
    have h := card_biUnion_lt_card_gen R fun c hc => one_notMem_colour (hRC hc)
    rw [card_biUnion_colours S hRC] at h
    have : (∑ c ∈ R, (c.card : ℚ)) + 1 ≤ m := by rw [hm]; exact_mod_cast h
    have : p ≤ dR := sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => Nat.cast_nonneg _
    linarith
  have hd1 : 1 ≤ d := by
    rw [hd, le_div_iff₀ (by exact_mod_cast Nat.card_pos), one_mul]
    exact card_le_card_group' _
  have ha0 : 0 ≤ a := div_nonneg hNpos.le hmpos.le
  have hNam : N = a * m := by rw [ha, div_mul_cancel₀ _ hmpos.ne']
  have hWT0 : 0 ≤ ∑ c ∈ R \ A, W c := sum_nonneg fun c _ => hW0 c
  have hWTR : ∑ c ∈ R \ A, W c ≤ d - 1 := by
    rw [← hWR]; exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun c _ _ => hW0 c
  have hdT : ∑ c ∈ R \ A, (c.card : ℚ) = dR - p := by linarith
  have hcase : (2 ≤ dR - p ∧ 0 ≤ ∑ c ∈ R \ A, W c ∧ ∑ c ∈ R \ A, W c ≤ d - 1) ∨
      (dR - p = 1 ∧ ∑ c ∈ R \ A, W c = 0) ∨
      (dR - p = 1 ∧ ∑ c ∈ R \ A, W c = 1 ∧ 2 ≤ d ∧ (Nat.card (gen A) : ℚ) * 2 = m) := by
    rw [← hdT]
    rcases Nat.lt_or_ge (R \ A).card 2 with h2 | h2
    · have h1 : (R \ A).card = 1 := by have := hTne.card_pos; omega
      obtain ⟨c, hc⟩ := card_eq_one.1 h1
      have hcT : c ∈ R \ A := hc ▸ mem_singleton_self c
      have hcR : c ∈ R := (mem_sdiff.1 hcT).1
      rw [hc, sum_singleton, sum_singleton]
      rcases Nat.lt_or_ge c.card 2 with hc2 | hc2
      · have hc1 : c.card = 1 := by have := one_le_card S (hRC hcR); omega
        have hAe : A = R.erase c := by
          ext x
          constructor
          · intro hx
            refine mem_erase.2 ⟨fun h => (mem_sdiff.1 hcT).2 (h ▸ hx), hA hx⟩
          · intro hx
            obtain ⟨hxc, hxR⟩ := mem_erase.1 hx
            by_contra hxA
            have : x ∈ R \ A := mem_sdiff.2 ⟨hxR, hxA⟩
            rw [hc, mem_singleton] at this
            exact hxc this
        rcases hWz c hcR hc1 with h0 | ⟨h1', hgm, hd2⟩
        · right; left; exact ⟨by rw [hc1]; norm_num, h0⟩
        · right; right
          refine ⟨by rw [hc1]; norm_num, h1', hd2, ?_⟩
          rw [hm, hAe, ← hgm]; push_cast; ring
      · left
        refine ⟨by exact_mod_cast hc2, ?_, ?_⟩
        · exact hW0 c
        · have := hWTR; rw [hc, sum_singleton] at this; exact this
    · left
      refine ⟨?_, hWT0, hWTR⟩
      calc (2 : ℚ) ≤ (R \ A).card := by exact_mod_cast h2
        _ = ∑ c ∈ R \ A, (1 : ℚ) := by simp
        _ ≤ ∑ c ∈ R \ A, (c.card : ℚ) :=
          sum_le_sum fun c hc => hcard1 c (mem_sdiff.1 hc).1
  have ineq := ineqR (N := N) (a := a) (d := d) (dR := dR) (α := α) (lm := lm) (p := p)
    (gA := (Nat.card (gen A) : ℚ)) (wT := ∑ c ∈ R \ A, W c) (m := m) hlm0 hlm1 e1 hlma hlmd
    hp1 hgA hd1 ha0 hNam hm2 hcase
  have hPT : N / Nat.card (gen A) - a ≤ ∑ c ∈ R \ A, (α * c.card - (1 - lm) * W c) / lm := by
    rw [hsumT _ sdiff_subset, le_div_iff₀ hlm0, hdT]
    have : lm * N / Nat.card (gen A) = N / Nat.card (gen A) * lm := by ring
    nlinarith [ineq]
  rw [rank_eq]
  linarith

omit [NeZero n] in
theorem gen_pair (g : DihedralGroup n) :
    gen ({{g, g⁻¹}} : Finset (Finset (DihedralGroup n))) = Subgroup.zpowers g := by
  have := gen_snoc ([] : List (Finset (DihedralGroup n))) g
  simpa [gen_empty] using this

theorem rank_top (hS : Subgroup.closure (S : Set (DihedralGroup n)) = ⊤) :
    rank (colours S) = (Fintype.card (DihedralGroup n) : ℚ) - 1 := by
  rw [rank_eq, gen_colours, hS, card_top, div_self card_pos_N.ne']

omit [NeZero n] in
/-- The rotation colours come before the reflection colours in the base polytope: the rank of
all colours is reached at `rotColours S ∪ (colours S \ rotColours S)`. -/
theorem union_sdiff_rot : rotColours S ∪ (colours S \ rotColours S) = colours S :=
  union_sdiff_of_subset (rotColours_subset S)

omit [NeZero n] in
theorem sdiff_union_rot : (colours S \ rotColours S) ∪ rotColours S = colours S :=
  sdiff_union_of_subset (rotColours_subset S)

/-- **The rotation part `w`** of the reflections-first point: the greedy vertex of the
contraction by the reflection colours, for an ordering with the half turn last. -/
theorem W_of_list (hS : Subgroup.closure (S : Set (DihedralGroup n)) = ⊤)
    (τ : List (Finset (DihedralGroup n))) (hτ : τ.Nodup) (hτR : τ.toFinset = rotColours S)
    (hlast : ∀ c ∈ rotColours S, c.card = 1 → ∃ τ', τ = τ' ++ [c]) :
    let W := greedy (contract rank (colours S \ rotColours S)) τ
    (∀ c, 0 ≤ W c) ∧
    (∑ c ∈ rotColours S, W c = (Fintype.card (DihedralGroup n) : ℚ) /
        Nat.card (gen (colours S \ rotColours S)) - 1) ∧
    (∀ c ∈ rotColours S, c.card = 1 → W c = 0 ∨ (W c = 1 ∧
      2 * Nat.card (gen ((rotColours S).erase c)) = Nat.card (gen (rotColours S)) ∧
      (2 : ℚ) ≤ (Fintype.card (DihedralGroup n) : ℚ) /
        Nat.card (gen (colours S \ rotColours S)))) := by
  intro W
  set R := rotColours S with hR
  set E := colours S \ R with hE
  set N : ℚ := (Fintype.card (DihedralGroup n) : ℚ) with hN
  have hNpos : 0 < N := card_pos_N
  refine ⟨fun c => greedy_nonneg (contract_mono rank_mono' E) τ c, ?_, ?_⟩
  · rw [← hτR, sum_greedy _ hτ, hτR]
    simp only [contract, union_empty]
    rw [sdiff_union_rot, rank_top S hS, rank_eq]
    ring
  intro c hcR hc1
  obtain ⟨τ', rfl⟩ := hlast c hcR hc1
  have hcτ' : c ∉ τ' := fun h => (List.nodup_append.1 hτ).2.2 _ h _ (by simp) rfl
  have hτ'R : τ'.toFinset = R.erase c := by
    rw [← hτR, List.toFinset_append]
    ext x
    simp only [mem_union, List.mem_toFinset, List.toFinset_cons, List.toFinset_nil,
      insert_empty, mem_singleton, mem_erase]
    constructor
    · intro hx; exact ⟨fun h => hcτ' (h ▸ hx), Or.inl hx⟩
    · rintro ⟨hxc, hx | hx⟩
      · exact hx
      · exact absurd hx hxc
  have hWc : W c = rank (colours S) - rank (E ∪ τ'.toFinset) := by
    simp only [W]
    rw [greedy_snoc, Pi.add_apply, greedy_apply_of_notMem _ hcτ', zero_add, Pi.single_eq_same]
    simp only [contract]
    have hR' : τ'.toFinset ∪ {c} = rotColours S := by
      rw [← hR, ← hτR, List.toFinset_append]; simp
    rw [hR', sdiff_union_rot]
  -- the colour is the half turn `z`
  obtain ⟨⟨-, k, hck, -, -⟩, -⟩ := rot_of_mem S hcR
  have hzz : r k * r k = 1 := by
    have hk : r k = (r k)⁻¹ := by
      by_contra hne
      rw [hck, card_pair hne] at hc1; exact absurd hc1 (by norm_num)
    calc r k * r k = r k * (r k)⁻¹ := by rw [← hk]
      _ = 1 := mul_inv_cancel _
  set Y := gen (E ∪ τ'.toFinset) with hY
  have hgR : gen R = gen τ'.toFinset ⊔ Subgroup.zpowers (r k) := by
    rw [← hτR, hck, gen_snoc]
  have htop : Y ⊔ Subgroup.zpowers (r k) = ⊤ := by
    rw [hY, gen_union, sup_assoc, ← hgR, ← gen_union, sdiff_union_rot, gen_colours, hS]
  have hle2 : Nat.card (⊤ : Subgroup (DihedralGroup n)) ≤ 2 * Nat.card Y := by
    rw [← htop]
    exact card_sup_zpowers_le hzz (Or.inl (normal_of_le_rot (zpowers_r_le_rot k)))
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le (le_top : Y ≤ ⊤)
  have hYpos : 0 < Nat.card Y := Nat.card_pos
  have hj2 : j ≤ 2 := by
    by_contra h
    have : Nat.card Y * 3 ≤ Nat.card Y * j := Nat.mul_le_mul_left _ (by omega)
    omega
  have hj0 : j ≠ 0 := by
    rintro rfl; rw [mul_zero] at hj; exact absurd hj (Nat.card_pos).ne'
  have hNY : N = Nat.card Y * j := by rw [hN, ← card_top, hj]; push_cast; ring
  have hWc' : W c = N / Nat.card Y - 1 := by
    rw [hWc, rank_top S hS, rank_eq]; ring
  have hYq : (0 : ℚ) < Nat.card Y := by exact_mod_cast hYpos
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  interval_cases j
  · left
    rw [hWc', hNY]; field_simp; ring
  · right
    have hW1 : W c = 1 := by rw [hWc', hNY]; field_simp; ring
    refine ⟨hW1, ?_, ?_⟩
    · have hzY : r k ∉ Y := by
        intro hz
        have : Y ⊔ Subgroup.zpowers (r k) = Y := sup_eq_left.2 (Subgroup.zpowers_le.2 hz)
        rw [htop] at this
        rw [← this] at hj
        have := (Nat.card_pos : 0 < Nat.card (⊤ : Subgroup (DihedralGroup n)))
        omega
      have hτY : gen τ'.toFinset ≤ Y := gen_mono subset_union_right
      have hlt : gen τ'.toFinset < gen R := by
        rw [hgR]
        refine lt_of_le_of_ne le_sup_left fun h => hzY (hτY ?_)
        rw [h]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      have h1 := two_mul_card_le_of_lt hlt
      have h2 : Nat.card (gen R) ≤ 2 * Nat.card (gen τ'.toFinset) := by
        rw [hgR]
        exact card_sup_zpowers_le hzz (Or.inl (normal_of_le_rot (zpowers_r_le_rot k)))
      rw [← hτ'R]; omega
    · have hEY : Nat.card (gen E) ≤ Nat.card Y :=
        Subgroup.card_le_of_le (gen_mono subset_union_left)
      have hEpos : (0 : ℚ) < Nat.card (gen E) := by exact_mod_cast Nat.card_pos
      rw [le_div_iff₀ hEpos, hNY]
      have : (Nat.card (gen E) : ℚ) ≤ Nat.card Y := by exact_mod_cast hEY
      push_cast; linarith

/-- The marginal of a reflection colour `c` after the rotation colours and a set `B` of other
reflection colours: at most `a / 2`, and at most `a / 2 − 1` once `B` is nonempty. -/
theorem marg_le {B : Finset (Finset (DihedralGroup n))} {c : Finset (DihedralGroup n)}
    (hB : B ⊆ colours S \ rotColours S) (hc : c ∈ colours S \ rotColours S) :
    rank (rotColours S ∪ (B ∪ {c})) - rank (rotColours S ∪ B) ≤
      (Fintype.card (DihedralGroup n) : ℚ) / Nat.card (gen (rotColours S)) / 2 -
        if B.Nonempty then 1 else 0 := by
  set R := rotColours S
  set N : ℚ := (Fintype.card (DihedralGroup n) : ℚ) with hN
  set m : ℚ := (Nat.card (gen R) : ℚ) with hm
  have hNpos : 0 < N := card_pos_N
  have hmpos : 0 < m := by rw [hm]; exact_mod_cast Nat.card_pos
  rw [rank_eq, rank_eq]
  have hX'pos : (0 : ℚ) < Nat.card (gen (R ∪ (B ∪ {c}))) := by exact_mod_cast Nat.card_pos
  have hXpos : (0 : ℚ) < Nat.card (gen (R ∪ B)) := by exact_mod_cast Nat.card_pos
  have hX'N : 1 ≤ N / Nat.card (gen (R ∪ (B ∪ {c}))) := by
    rw [le_div_iff₀ hX'pos, one_mul]; exact card_le_card_group' _
  split_ifs with hBne
  · obtain ⟨c', hc'⟩ := hBne
    obtain ⟨⟨-, b, hcb, -⟩, -, hnr⟩ := refl_of_mem S (hB hc')
    have hx : sr b ∈ gen (R ∪ B) :=
      Subgroup.subset_closure (mem_coe.2 (mem_biUnion.2 ⟨c', mem_union_right _ hc',
        by rw [hcb]; exact mem_insert_self _ _⟩))
    have hlt : gen R < gen (R ∪ B) := by
      refine lt_of_le_of_ne (gen_mono subset_union_left) fun h => ?_
      rw [← h] at hx
      exact sr_notMem_rot b (gen_rotColours_le S hx)
    have h2 : (2 : ℚ) * m ≤ Nat.card (gen (R ∪ B)) := by
      rw [hm]; exact_mod_cast two_mul_card_le_of_lt hlt
    have : N / Nat.card (gen (R ∪ B)) ≤ N / m / 2 := by
      rw [div_div, mul_comm m 2]
      exact div_le_div_of_nonneg_left hNpos.le (by positivity) h2
    linarith
  · rw [not_nonempty_iff_eq_empty] at hBne
    subst hBne
    obtain ⟨⟨-, b, hcb, -⟩, -, -⟩ := refl_of_mem S hc
    have hgen : gen (R ∪ (∅ ∪ {c})) = gen R ⊔ Subgroup.zpowers (sr b) := by
      rw [empty_union, gen_union, hcb, gen_pair]
    have hss : sr b * sr b = 1 := by rw [sr_mul_sr, sub_self, r_zero, one_def]
    have hle : Nat.card (gen (R ∪ (∅ ∪ {c}))) ≤ 2 * Nat.card (gen R) := by
      rw [hgen]
      exact card_sup_zpowers_le hss (Or.inr (normal_of_le_rot (gen_rotColours_le S)))
    have hle' : (Nat.card (gen (R ∪ (∅ ∪ {c}))) : ℚ) ≤ 2 * m := by
      rw [hm]; exact_mod_cast hle
    have : N / (2 * m) ≤ N / Nat.card (gen (R ∪ (∅ ∪ {c}))) :=
      div_le_div_of_nonneg_left hNpos.le hX'pos hle'
    rw [union_empty]
    have e : N / (2 * m) = N / m / 2 := by rw [div_div, mul_comm]
    linarith

/-- **The reflection part `u`** of the rotations-first point: the mean of the greedy vertices
of the contraction by the rotation colours for an ordering of the reflection colours and its
reverse. -/
theorem u_facts (hS : Subgroup.closure (S : Set (DihedralGroup n)) = ⊤)
    (π : List (Finset (DihedralGroup n))) (hπ : π.Nodup)
    (hπS : π.toFinset = colours S \ rotColours S) :
    let u := (1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π +
      (1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π.reverse
    (∀ c, 0 ≤ u c) ∧
    (∑ c ∈ colours S \ rotColours S, u c = (Fintype.card (DihedralGroup n) : ℚ) /
        Nat.card (gen (rotColours S)) - 1) ∧
    (2 ≤ (colours S \ rotColours S).card → ∀ c ∈ colours S \ rotColours S,
      u c ≤ ((Fintype.card (DihedralGroup n) : ℚ) / Nat.card (gen (rotColours S)) - 1) / 2) := by
  intro u
  have hmono := contract_mono rank_mono' (rotColours S)
  have hsum : ∀ l : List (Finset (DihedralGroup n)), l.Nodup →
      l.toFinset = colours S \ rotColours S →
      ∑ c ∈ colours S \ rotColours S, greedy (contract rank (rotColours S)) l c =
        (Fintype.card (DihedralGroup n) : ℚ) / Nat.card (gen (rotColours S)) - 1 := by
    intro l hl hlS
    rw [← hlS, sum_greedy _ hl, hlS]
    simp only [contract, union_empty]
    rw [union_sdiff_rot, rank_top S hS, rank_eq]
    ring
  refine ⟨fun c => ?_, ?_, ?_⟩
  · simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := greedy_nonneg hmono π c
    have := greedy_nonneg hmono π.reverse c
    positivity
  · simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum π hπ hπS,
      hsum π.reverse (List.nodup_reverse.2 hπ) (by rw [List.toFinset_reverse, hπS])]
    ring
  · intro h2 c hc
    obtain ⟨π₁, π₂, rfl⟩ := List.append_of_mem (List.mem_toFinset.1 (hπS ▸ hc))
    have hrev : (π₁ ++ c :: π₂).reverse = π₂.reverse ++ c :: π₁.reverse := by simp
    have hπ' : (π₂.reverse ++ c :: π₁.reverse).Nodup := hrev ▸ List.nodup_reverse.2 hπ
    have hsub : ∀ x ∈ π₁ ++ c :: π₂, x ∈ colours S \ rotColours S := fun x hx =>
      hπS ▸ List.mem_toFinset.2 hx
    have hB1 : π₁.toFinset ⊆ colours S \ rotColours S := fun x hx =>
      hsub x (List.mem_append_left _ (List.mem_toFinset.1 hx))
    have hB2 : π₂.reverse.toFinset ⊆ colours S \ rotColours S := fun x hx =>
      hsub x (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_reverse.1 (List.mem_toFinset.1 hx))))
    have g1 := greedy_mid (contract rank (rotColours S)) hπ
    have g2 := greedy_mid (contract rank (rotColours S)) hπ'
    have m1 := marg_le S hB1 hc
    have m2 := marg_le S hB2 hc
    simp only [contract] at g1 g2
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrev, g1, g2]
    -- one of the two prefixes is nonempty
    have hne : π₁.toFinset.Nonempty ∨ π₂.reverse.toFinset.Nonempty := by
      by_contra h
      simp only [not_or, not_nonempty_iff_eq_empty, List.toFinset_eq_empty_iff,
        List.reverse_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [← hπS] at h2
      simp at h2
    split_ifs at m1 m2 with k1 k2 k2
    · linarith
    · linarith
    · linarith
    · rcases hne with h | h <;> contradiction

theorem nodup_split {ι : Type*} [DecidableEq ι] {l₁ l₂ : List ι} {E A : Finset ι}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (e₁ : l₁.toFinset = A) (e₂ : l₂.toFinset = E \ A) :
    (l₁ ++ l₂).Nodup := by
  refine List.Nodup.append h₁ h₂ ?_
  rw [List.disjoint_iff_ne]
  rintro x hx y hy rfl
  have hx' : x ∈ A := by rw [← e₁]; exact List.mem_toFinset.2 hx
  have hy' : x ∈ E \ A := by rw [← e₂]; exact List.mem_toFinset.2 hy
  exact (mem_sdiff.1 hy').2 hx'

/-- An ordering of the rotation colours with the half turn last. -/
theorem exists_tau : ∃ τ : List (Finset (DihedralGroup n)), τ.Nodup ∧
    τ.toFinset = rotColours S ∧
    ∀ c ∈ rotColours S, c.card = 1 → ∃ τ', τ = τ' ++ [c] := by
  by_cases hz : ∃ c ∈ rotColours S, c.card = 1
  · obtain ⟨c, hc, hc1⟩ := hz
    refine ⟨((rotColours S).erase c).toList ++ [c], ?_, ?_, ?_⟩
    · refine List.Nodup.append (nodup_toList _) (List.nodup_singleton _) ?_
      rw [List.disjoint_iff_ne]
      rintro x hx y hy rfl
      rw [List.mem_singleton] at hy
      subst hy
      simp at hx
    · ext x
      simp only [List.toFinset_append, toList_toFinset, List.toFinset_cons, List.toFinset_nil,
        insert_empty, mem_union, mem_erase, mem_singleton]
      constructor
      · rintro (⟨-, hx⟩ | rfl)
        · exact hx
        · exact hc
      · intro hx
        by_cases h : x = c
        · exact Or.inr h
        · exact Or.inl ⟨h, hx⟩
    · intro c' hc' hc1'
      rw [rot_card_one_unique S hc' hc hc1' hc1]
      exact ⟨_, rfl⟩
  · refine ⟨(rotColours S).toList, nodup_toList _, toList_toFinset _, fun c hc hc1 => ?_⟩
    exact absurd ⟨c, hc, hc1⟩ hz

/-- **The reflections-first point** is a convex combination of greedy vertices of orderings
with the reflection colours first. -/
theorem memQ (u : Finset (DihedralGroup n) → ℚ) {lm α : ℚ}
    (hbase : IsBase rank (colours S \ rotColours S) (fun c => (α - lm * u c) / (1 - lm)))
    (τ : List (Finset (DihedralGroup n))) (hτ : τ.Nodup) (hτR : τ.toFinset = rotColours S) :
    (fun c => if c ∈ colours S \ rotColours S then (α - lm * u c) / (1 - lm) else
      greedy (contract rank (colours S \ rotColours S)) τ c) ∈
      convexHull ℚ (greedySetFirst rank (colours S) (colours S \ rotColours S)) := by
  have hW0 : ∀ c ∉ rotColours S, greedy (contract rank (colours S \ rotColours S)) τ c = 0 :=
    fun c hc => greedy_apply_of_notMem _ fun h => hc (hτR ▸ List.mem_toFinset.2 h)
  have hCSr : colours S \ (colours S \ rotColours S) = rotColours S :=
    Finset.sdiff_sdiff_eq_self (rotColours_subset S)
  apply mem_convexHull_first_of_split
  · intro c hc
    have h1 : c ∉ colours S \ rotColours S := fun h => hc (sdiff_subset h)
    have h2 : c ∉ rotColours S := fun h => hc (rotColours_subset S h)
    simp only [h1, ↓reduceIte]
    exact hW0 c h2
  · apply mem_convexHull_greedy rank_submodular _ (restrict_eq_zero _)
    exact isBase_congr (fun c hc => by simp only [BasePolytope.restrict, hc, ↓reduceIte]) hbase
  · have : BasePolytope.restrict (colours S \ (colours S \ rotColours S)) (fun c =>
        if c ∈ colours S \ rotColours S then (α - lm * u c) / (1 - lm) else
          greedy (contract rank (colours S \ rotColours S)) τ c) =
        greedy (contract rank (colours S \ rotColours S)) τ := by
      funext c
      rw [hCSr]
      simp only [BasePolytope.restrict]
      by_cases hc : c ∈ rotColours S
      · have : c ∉ colours S \ rotColours S := fun h => (mem_sdiff.1 h).2 hc
        simp [hc, this]
      · simp [hc, hW0 c hc]
    rw [this]
    exact subset_convexHull _ _ ⟨τ, hτ, by rw [hτR, hCSr], rfl⟩

/-- **The rotations-first point** is a convex combination of greedy vertices of orderings with
the rotation colours first. -/
theorem memP (W : Finset (DihedralGroup n) → ℚ) {lm α : ℚ}
    (hbase : IsBase rank (rotColours S) (fun c => (α * c.card - (1 - lm) * W c) / lm))
    (π : List (Finset (DihedralGroup n))) (hπ : π.Nodup)
    (hπS : π.toFinset = colours S \ rotColours S) :
    (fun c => if c ∈ rotColours S then (α * c.card - (1 - lm) * W c) / lm else
      ((1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π +
        (1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π.reverse) c) ∈
      convexHull ℚ (greedySetFirst rank (colours S) (rotColours S)) := by
  have hu0 : ∀ c ∉ colours S \ rotColours S, ((1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π +
      (1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π.reverse) c = 0 := by
    intro c hc
    have h1 : c ∉ π := fun h => hc (hπS ▸ List.mem_toFinset.2 h)
    have h2 : c ∉ π.reverse := fun h => h1 (List.mem_reverse.1 h)
    simp [greedy_apply_of_notMem _ h1, greedy_apply_of_notMem _ h2]
  apply mem_convexHull_first_of_split
  · intro c hc
    have h2 : c ∉ rotColours S := fun h => hc (rotColours_subset S h)
    simp only [h2, ↓reduceIte]
    exact hu0 c fun h => hc (sdiff_subset h)
  · apply mem_convexHull_greedy rank_submodular _ (restrict_eq_zero _)
    exact isBase_congr (fun c hc => by simp only [BasePolytope.restrict, hc, ↓reduceIte]) hbase
  · have : BasePolytope.restrict (colours S \ rotColours S) (fun c => if c ∈ rotColours S then
        (α * c.card - (1 - lm) * W c) / lm else
        ((1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π +
          (1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π.reverse) c) =
        (1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π +
          (1 / 2 : ℚ) • greedy (contract rank (rotColours S)) π.reverse := by
      funext c
      simp only [BasePolytope.restrict]
      by_cases hc : c ∈ colours S \ rotColours S
      · have : c ∉ rotColours S := (mem_sdiff.1 hc).2
        simp only [hc, this, ↓reduceIte]
      · simp only [hc, ↓reduceIte]
        exact (hu0 c hc).symm
    rw [this]
    have h1 : greedy (contract rank (rotColours S)) π ∈
        greedySet (contract rank (rotColours S)) (colours S \ rotColours S) := ⟨π, hπ, hπS, rfl⟩
    have h2 : greedy (contract rank (rotColours S)) π.reverse ∈
        greedySet (contract rank (rotColours S)) (colours S \ rotColours S) :=
      ⟨π.reverse, List.nodup_reverse.2 hπ, by rw [List.toFinset_reverse, hπS], rfl⟩
    exact convex_convexHull ℚ _ (subset_convexHull ℚ _ h1) (subset_convexHull ℚ _ h2)
      (by norm_num) (by norm_num) (by norm_num)

local notation "𝒞" => colours S
local notation "ℛ" => rotColours S

/-- **Every connected Cayley graph of a dihedral group has a fair traversal.** For every set
`S` of elements of `DihedralGroup n` that generates it, there is a nonempty list of Hamiltonian
paths of `mulCayley S` using every edge equally often, in the shape of the site's target for
`gillibert-fair-traversal`. (The identity in `S`, if any, adds no edge.) -/
theorem fair_dihedral
    (hS : Subgroup.closure (S : Set (DihedralGroup n)) = ⊤) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧ ∃ (a b : Fin r → DihedralGroup n)
      (P : ∀ i, (SimpleGraph.mulCayley (S : Set (DihedralGroup n))).Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ (SimpleGraph.mulCayley (S : Set (DihedralGroup n))).edgeSet,
          (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  set N : ℚ := (Fintype.card (DihedralGroup n) : ℚ) with hN
  have hRC : ℛ ⊆ 𝒞 := rotColours_subset S
  have hNpos : 0 < N := card_pos_N
  have hN2 : 2 ≤ N := by
    rw [hN, DihedralGroup.card]
    have := NeZero.pos n
    have : (1 : ℚ) ≤ n := by exact_mod_cast this
    push_cast; linarith
  have hgenC : gen 𝒞 = ⊤ := by rw [gen_colours, hS]
  have hSrne : (𝒞 \ ℛ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    have : gen 𝒞 ≤ rot n := (gen_mono h).trans (gen_rotColours_le S)
    rw [hgenC] at this
    exact sr_notMem_rot 0 (this (Subgroup.mem_top _))
  have hγ : ∃ γ ∈ S, γ ≠ 1 := by
    obtain ⟨c, hc⟩ := hSrne
    obtain ⟨g, hg, hg1, -⟩ := mem_colours.1 (sdiff_subset hc)
    exact ⟨g, hg, hg1⟩
  set l : ℚ := ((𝒞 \ ℛ).card : ℚ) with hl
  set dR : ℚ := ∑ c ∈ ℛ, (c.card : ℚ) with hdR
  have hl1 : 1 ≤ l := by rw [hl]; exact_mod_cast hSrne.card_pos
  have hdR0 : 0 ≤ dR := sum_nonneg fun _ _ => Nat.cast_nonneg _
  set α : ℚ := (N - 1) / (dR + l) with hα
  have hαpos : 0 < α := div_pos (by linarith) (by linarith)
  have hcard1 : ∀ c ∈ 𝒞 \ ℛ, c.card = 1 := fun c hc => (refl_of_mem S hc).2.1
  set x : Finset (DihedralGroup n) → ℚ := fun c => if c ∈ 𝒞 then α * c.card else 0 with hx
  set V := greedySetFirst rank 𝒞 ℛ ∪ greedySetFirst rank 𝒞 (𝒞 \ ℛ) with hV
  refine fair_of_hull S hS hγ hαpos V ?_ (x := x) (fun c hc => by simp only [hx, hc, ↓reduceIte])
    ?_
  · rintro v (⟨l₁, l₂, h₁, e₁, h₂, e₂, rfl⟩ | ⟨l₁, l₂, h₁, e₁, h₂, e₂, rfl⟩)
    · refine ⟨l₁ ++ l₂, by rw [List.toFinset_append, e₁, e₂, union_sdiff_rot], rfl, ?_⟩
      exact exists_nested_rotFirst (colours_disjoint S) l₁ l₂ (nodup_split h₁ h₂ e₁ e₂)
        (fun c hc => (rot_of_mem S (e₁ ▸ List.mem_toFinset.2 hc)).1)
        (fun c hc => (refl_of_mem S (e₂ ▸ List.mem_toFinset.2 hc)).1)
    · have e₂' : l₂.toFinset = ℛ := e₂.trans (Finset.sdiff_sdiff_eq_self hRC)
      refine ⟨l₁ ++ l₂, by rw [List.toFinset_append, e₁, e₂', sdiff_union_rot], rfl, ?_⟩
      exact exists_nested_reflFirst (colours_disjoint S) l₁ l₂ (nodup_split h₁ h₂ e₁ e₂)
        (fun c hc => (refl_of_mem S (e₁ ▸ List.mem_toFinset.2 hc)).1)
        (fun c hc => (rot_of_mem S (e₂' ▸ List.mem_toFinset.2 hc)).1)
  obtain ⟨τ, hτ, hτR, hlast⟩ := exists_tau S
  obtain ⟨hW0, hWR, hWz⟩ := W_of_list S hS τ hτ hτR hlast
  have hWout : ∀ c ∉ ℛ, greedy (contract rank (𝒞 \ ℛ)) τ c = 0 :=
    fun c hc => greedy_apply_of_notMem _ fun h => hc (hτR ▸ List.mem_toFinset.2 h)
  by_cases hR0 : ℛ = ∅
  · -- only reflection colours: the point itself is in the reflections-first hull
    apply convexHull_mono (show greedySetFirst rank 𝒞 (𝒞 \ ℛ) ⊆ V from Set.subset_union_right)
    have hSrC : 𝒞 \ ℛ = 𝒞 := by rw [hR0, sdiff_empty]
    have hd1 : N / Nat.card (gen (𝒞 \ ℛ)) = 1 := by
      rw [hSrC, hgenC, card_top, div_self hNpos.ne']
    have hdR : dR = 0 := by rw [hdR, hR0, sum_empty]
    have hbase := baseS S (lm := 0) (a := 1) (α := α) (fun _ => 0) le_rfl one_pos
      (by rw [hd1, ← hl, hα, hdR]; field_simp; ring) (by rw [zero_mul]; exact hαpos.le)
      (fun _ => le_rfl) (by simp) (fun _ _ _ => by simp)
    have key := memQ S (fun _ => 0) hbase τ hτ hτR
    convert key using 1
    funext c
    by_cases hc : c ∈ 𝒞
    · have hc' : c ∈ 𝒞 \ ℛ := by rw [hSrC]; exact hc
      simp only [hx, hc, hc', ↓reduceIte, hcard1 c hc']
      ring
    · have hc' : c ∉ 𝒞 \ ℛ := by rw [hSrC]; exact hc
      have hcR : c ∉ ℛ := fun h => hc (hRC h)
      simp only [hx, hc, hc', ↓reduceIte]
      exact (hWout c hcR).symm
  · -- the mixture
    have hRne : Finset.Nonempty ℛ := nonempty_iff_ne_empty.2 hR0
    set m : ℚ := (Nat.card (gen ℛ) : ℚ) with hm
    set h : ℚ := (Nat.card (gen (𝒞 \ ℛ)) : ℚ) with hh
    have hmpos : 0 < m := by rw [hm]; exact_mod_cast Nat.card_pos
    have hhpos : 0 < h := by rw [hh]; exact_mod_cast Nat.card_pos
    have D : MixData N (N / m) m (N / h) h dR l := by
      refine ⟨(div_mul_cancel₀ _ hmpos.ne').symm, (div_mul_cancel₀ _ hhpos.ne').symm, ?_, ?_,
        hl1, ?_, ?_, ?_⟩
      · obtain ⟨c, hc⟩ := hRne
        calc (1 : ℚ) ≤ c.card := by exact_mod_cast one_le_card S (hRC hc)
          _ ≤ dR := single_le_sum (fun _ _ => Nat.cast_nonneg _) hc
      · have h' := card_biUnion_lt_card_gen ℛ fun c hc => one_notMem_colour (hRC hc)
        rw [card_biUnion_colours S hRC] at h'
        have : dR + 1 ≤ m := by rw [hdR, hm]; exact_mod_cast h'
        linarith
      · have h' := two_mul_card_le (gen (𝒞 \ ℛ)) ((𝒞 \ ℛ).biUnion id) (fun y hy => by
            obtain ⟨c, hc, hy⟩ := mem_biUnion.1 hy
            exact (refl_of_mem S hc).2.2 y hy)
          (fun y hy => Subgroup.subset_closure (mem_coe.2 hy))
        rw [card_biUnion_colours S sdiff_subset, sum_congr rfl hcard1, sum_const, smul_eq_mul,
          mul_one] at h'
        rw [hl, hh]; exact_mod_cast h'
      · rw [le_div_iff₀ hmpos, one_mul]; exact card_le_card_group' _
      · rw [le_div_iff₀ hhpos, one_mul]; exact card_le_card_group' _
    obtain ⟨hl0, hl1', e1, e2, hla, hld, -⟩ := lam_facts D
    set lm := lam N (N / m) (N / h) dR l with hlm
    obtain ⟨hu0, huS, hu1⟩ := u_facts S hS (𝒞 \ ℛ).toList (nodup_toList _) (toList_toFinset _)
    have hbR := baseR S (greedy (contract rank (𝒞 \ ℛ)) τ) hl0 hl1' e1 hla hld hW0 hWR hWz
    have hbS := baseS S (lm := lm) (a := N / m) (α := α) _ hl0.le hl1' e2 hla hu0 huS hu1
    have hP := memP S _ hbR (𝒞 \ ℛ).toList (nodup_toList _) (toList_toFinset _)
    have hQ := memQ S _ hbS τ hτ hτR
    have hmix := convex_convexHull ℚ V
      (convexHull_mono (show greedySetFirst rank 𝒞 ℛ ⊆ V from Set.subset_union_left) hP)
      (convexHull_mono (show greedySetFirst rank 𝒞 (𝒞 \ ℛ) ⊆ V from Set.subset_union_right) hQ) hl0.le (by linarith : (0 : ℚ) ≤ 1 - lm)
      (by ring : lm + (1 - lm) = 1)
    convert hmix using 1
    funext c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hcR : c ∈ ℛ
    · have hcC : c ∈ 𝒞 := hRC hcR
      have hcS : c ∉ 𝒞 \ ℛ := fun h => (mem_sdiff.1 h).2 hcR
      simp only [hx, hcC, hcR, hcS, ↓reduceIte]
      have hαd : α * (dR + l) = N - 1 := by rw [hα]; field_simp
      field_simp
      linear_combination (c.card : ℚ) * hαd
    · by_cases hcS : c ∈ 𝒞 \ ℛ
      · have hcC : c ∈ 𝒞 := sdiff_subset hcS
        simp only [hx, hcC, hcR, hcS, ↓reduceIte, hcard1 c hcS]
        have : (1 : ℚ) - lm ≠ 0 := by linarith
        field_simp
        ring
      · have hcC : c ∉ 𝒞 := fun h => hcS (mem_sdiff.2 ⟨h, hcR⟩)
        have h1 : c ∉ (𝒞 \ ℛ).toList := fun h => hcS (mem_toList.1 h)
        have h2 : c ∉ (𝒞 \ ℛ).toList.reverse := fun h => h1 (List.mem_reverse.1 h)
        simp only [hx, hcC, hcR, hcS, ↓reduceIte, hWout c hcR, greedy_apply_of_notMem _ h1,
          greedy_apply_of_notMem _ h2]
        ring

end FairDihedral
