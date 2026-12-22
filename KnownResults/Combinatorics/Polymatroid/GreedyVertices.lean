module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.SDiff
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.RingNF
public import TauCeti.Order.Lattice.Submodular
import all TauCeti.Order.Lattice.Submodular

/-!
# The base polytope of a submodular function is the hull of its greedy vertices

Let `f` be a function on the finite subsets of a type, submodular:
`f (A ∪ B) + f (A ∩ B) ≤ f A + f B`. Its *base polytope* on a finite ground set `E` is the set
of `y` with `y(A) ≤ f A − f ∅` for every `A ⊆ E` and `y(E) = f E − f ∅` (`BasePolytope.IsBase`;
we do not ask `f ∅ = 0`, only differences of `f` matter). An ordering `σ` of `E` has a *greedy
vertex* (`BasePolytope.greedy`): `σ_i` gets `f (σ_0, …, σ_i) − f (σ_0, …, σ_(i−1))`.

**Theorem** (`BasePolytope.mem_convexHull_greedy`). Every point of the base polytope is a convex
combination of greedy vertices of orderings of `E`, over any linearly ordered field (so with
rational weights when `f` is rational). Also the version that keeps a tight set first
(`BasePolytope.mem_convexHull_greedy_append`): if `y(A₀) = f A₀ − f ∅`, the orderings can be
taken to start with `A₀`.

Source: J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial
Structures and their Applications* (Calgary, 1969), Gordon and Breach, 1970, pp. 69–87: the
greedy vertices are the vertices of the polymatroid's base polytope. The
same statement for supermodular games: L. S. Shapley, "Cores of convex games", Int. J. Game
Theory 1 (1971), pp. 11–26.

The proof here is ours and constructive, by induction on the ground set: from a greedy vertex
`v`, go through `y` until the polytope's boundary, at `z = v + t (y − v)`; `z` is tight on some
`A₀` with `∅ ≠ A₀ ≠ E`, so it splits into a point of the base polytope of `f` on `A₀` and one of
the contraction `B ↦ f (A₀ ∪ B)` on `E \ A₀` (`BasePolytope.contract`); the greedy vertices of
the two concatenate (`BasePolytope.greedy_append`). Monotonicity of `f` is not needed.

Searched: Mathlib has matroids but no polymatroids or submodular set functions; Tau
Ceti has submodularity on a lattice (`TauCeti.IsSubmodular`, `TauCeti/Order/Lattice/Submodular.lean`),
used here on `Finset ι`. Tau Ceti also has the base polytope over `ℝ` on a finite type with
`f ∅ = 0` (`TauCeti.basePolytope`, `Combinatorics/Optimization/BasePolytope.lean`): its greedy
vertices are its marginal vectors (`TauCeti.marginalVector_mem_basePolytope`, our
`isBase_greedy`), and Weber's inclusion (`TauCeti.core_subset_convexHull_range_marginalVector`,
`GameTheory/Cooperative/Weber.lean`) gives our main theorem over `ℝ`, through
`TauCeti.basePolytope_eq_neg_core`. Its proof separates by a hyperplane, so it holds over `ℝ`
only; the fair-path files need convex combinations with rational weights and the version with a
tight set first, so they keep this file. PaperLib v4.36.0 (not importable here) has integer polymatroids
(`PaperLib/Combinatorics/Polymatroid/`): base polymatroids `BasePolymatroid` with their bases,
Edmonds' greedy base for a linear order (`BasePolymatroid.greedyBase`, `isBase_greedyBase`, in
`Equiv.lean`), tightness along chains, and the rank as the largest sum over bases
(`BasePolymatroid.rk_eq_sup'_sum`), over `ℤ`. Its generalized permutahedra have the convex-hull
statement over `ℝ`: for a supermodular `z` with `z ∅ = 0`, the base polyhedron is the convex hull
of the greedy vertices (`PaperLib.GeneralizedPermutahedron.basePolyhedron_eq_convexHull_greedyVertex`
in
[`PaperLib/Combinatorics/Polytope/GeneralizedPermutahedron/Vertices.lean`](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/Polytope/GeneralizedPermutahedron/Vertices.lean),
citing the 2003 reprint of Edmonds' paper and Fujishige 2005; supermodular with lower bounds
there is submodular with upper bounds here, after a change of sign). This file is the Mathlib and
Tau Ceti version, over any linearly ordered field, with its own constructive proof. Our `greedy`
of an integer rank is its `greedyBase` (`MusicConjectures/Paths/GreedyBaseBridge.lean`). The namespace is `BasePolytope`, not
`Polymatroid`, which is PaperLib's structure.
-/

@[expose] public section

namespace BasePolytope

open Finset Pointwise TauCeti

variable {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The contraction of `f` by `A`: `B ↦ f (A ∪ B)`. -/
def contract (f : Finset ι → 𝕜) (A : Finset ι) : Finset ι → 𝕜 := fun B => f (A ∪ B)

/-- `y` lies in the base polytope of `f` on the ground set `E`. -/
def IsBase (f : Finset ι → 𝕜) (E : Finset ι) (y : ι → 𝕜) : Prop :=
  (∀ A ⊆ E, ∑ a ∈ A, y a ≤ f A - f ∅) ∧ ∑ a ∈ E, y a = f E - f ∅

/-- The greedy vertex of an ordering: its first element gets `f {a} − f ∅`, the rest is the
greedy vertex of the contraction by `{a}`. -/
def greedy (f : Finset ι → 𝕜) : List ι → ι → 𝕜
  | [] => 0
  | a :: l => Pi.single a (f {a} - f ∅) + greedy (contract f {a}) l

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem contract_empty (f : Finset ι → 𝕜) : contract f ∅ = f := by
  funext B; simp [contract]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem contract_contract (f : Finset ι → 𝕜) (A B : Finset ι) :
    contract (contract f A) B = contract f (A ∪ B) := by
  funext C; simp [contract, union_assoc]

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem contract_apply_empty (f : Finset ι → 𝕜) (A : Finset ι) : contract f A ∅ = f A := by
  simp [contract]

omit [IsStrictOrderedRing 𝕜] in
/-- A contraction of a submodular function is submodular. -/
theorem isSubmodular_contract {f : Finset ι → 𝕜} (hf : IsSubmodular f) (A : Finset ι) :
    IsSubmodular (contract f A) := by
  intro B C
  have := hf.apply (A ∪ B) (A ∪ C)
  simp only [BasePolytope.contract]
  rwa [show A ∪ (B ∪ C) = A ∪ B ∪ (A ∪ C) by ext; simp; tauto,
    show A ∪ B ∩ C = (A ∪ B) ∩ (A ∪ C) by rw [union_inter_distrib_left]]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem greedy_apply_of_notMem (f : Finset ι → 𝕜) {l : List ι} {x : ι} (hx : x ∉ l) :
    greedy f l x = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hx
    simp [greedy, ih _ hx.2, hx.1]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem greedy_append (f : Finset ι → 𝕜) (l₁ l₂ : List ι) :
    greedy f (l₁ ++ l₂) = greedy f l₁ + greedy (contract f l₁.toFinset) l₂ := by
  induction l₁ generalizing f with
  | nil => simp [greedy, contract_empty]
  | cons a l ih =>
    simp only [List.cons_append, greedy, ih, contract_contract, add_assoc]
    congr 3
    ext; simp

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The sum of the greedy vertex of a duplicate-free ordering over the whole ordering. -/
theorem sum_greedy (f : Finset ι → 𝕜) {l : List ι} (hl : l.Nodup) :
    ∑ x ∈ l.toFinset, greedy f l x = f l.toFinset - f ∅ := by
  induction l generalizing f with
  | nil => simp [greedy]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∉ l.toFinset := by simpa using hl.1
    simp only [greedy, Pi.add_apply, sum_add_distrib, sum_pi_single', List.toFinset_cons,
      sum_insert ha, greedy_apply_of_notMem _ hl.1,
      ih _ hl.2, contract, union_empty]
    rw [Pi.single_eq_same, ite_eq_right ha, insert_eq]
    ring

/-- **Greedy vertices lie in the base polytope** (Edmonds). -/
theorem isBase_greedy {f : Finset ι → 𝕜} (hf : IsSubmodular f) {l : List ι} (hl : l.Nodup) :
    IsBase f l.toFinset (greedy f l) := by
  refine ⟨?_, sum_greedy f hl⟩
  induction l generalizing f with
  | nil =>
    intro A hA
    rw [List.toFinset_nil, subset_empty] at hA
    simp [hA]
  | cons a l ih =>
    intro A hA
    rw [List.nodup_cons] at hl
    have ih' := ih (isSubmodular_contract hf {a}) hl.2
    simp only [contract, union_empty] at ih'
    have hg : greedy (contract f {a}) l a = 0 := greedy_apply_of_notMem _ hl.1
    simp only [greedy, Pi.add_apply, sum_add_distrib, sum_pi_single']
    by_cases haA : a ∈ A
    · rw [ite_eq_left haA, ← sum_erase_add _ _ haA, hg, add_zero]
      have hsub : A.erase a ⊆ l.toFinset := by
        intro x hx
        have hx' := hA (mem_of_mem_erase hx)
        rw [List.toFinset_cons, mem_insert] at hx'
        exact hx'.resolve_left (ne_of_mem_erase hx)
      have := ih' _ hsub
      rw [show {a} ∪ A.erase a = A by rw [← insert_eq, insert_erase haA]] at this
      linarith
    · rw [ite_eq_right haA, zero_add]
      have hsub : A ⊆ l.toFinset := by
        intro x hx
        have hx' := hA hx
        rw [List.toFinset_cons, mem_insert] at hx'
        exact hx'.resolve_left (fun h => haA (h ▸ hx))
      have h1 := ih' _ hsub
      have h2 := hf.apply A {a}
      rw [show A ∩ {a} = ∅ by
        ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
        rintro hx rfl; exact haA hx, union_comm] at h2
      linarith

/-! ### Splitting at a tight set -/

/-- The restriction of `y` to `A` (zero outside). -/
def restrict (A : Finset ι) (y : ι → 𝕜) : ι → 𝕜 := fun x => if x ∈ A then y x else 0

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem sum_restrict_of_subset {A B : Finset ι} (y : ι → 𝕜) (h : B ⊆ A) :
    ∑ x ∈ B, restrict A y x = ∑ x ∈ B, y x :=
  sum_congr rfl fun _ hx => ite_eq_left (h hx)

omit [IsStrictOrderedRing 𝕜] in
theorem isBase_restrict_of_tight {f : Finset ι → 𝕜} {E A : Finset ι} {y : ι → 𝕜}
    (hy : IsBase f E y) (hA : A ⊆ E) (ht : ∑ a ∈ A, y a = f A - f ∅) :
    IsBase f A (restrict A y) := by
  refine ⟨fun B hB => ?_, ?_⟩
  · rw [sum_restrict_of_subset _ hB]; exact hy.1 B (hB.trans hA)
  · rw [sum_restrict_of_subset _ subset_rfl, ht]

theorem isBase_contract_of_tight {f : Finset ι → 𝕜} {E A : Finset ι} {y : ι → 𝕜}
    (hy : IsBase f E y) (hA : A ⊆ E) (ht : ∑ a ∈ A, y a = f A - f ∅) :
    IsBase (contract f A) (E \ A) (restrict (E \ A) y) := by
  refine ⟨fun B hB => ?_, ?_⟩
  · rw [sum_restrict_of_subset _ hB, contract_apply_empty]
    have hdisj : Disjoint A B := disjoint_of_subset_right hB disjoint_sdiff
    have h1 := hy.1 (A ∪ B) (union_subset hA (hB.trans sdiff_subset))
    rw [sum_union hdisj, ht] at h1
    simp only [contract]
    linarith
  · rw [sum_restrict_of_subset _ subset_rfl, contract_apply_empty]
    simp only [contract]
    rw [union_sdiff_of_subset hA]
    have h1 := hy.2
    rw [← sdiff_union_of_subset hA, sum_union sdiff_disjoint, ht] at h1
    rw [sdiff_union_of_subset hA] at h1
    linarith

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem restrict_add_restrict {E A : Finset ι} (y : ι → 𝕜)
    (hy : ∀ x ∉ E, y x = 0) : restrict A y + restrict (E \ A) y = y := by
  funext x
  simp only [Pi.add_apply, restrict, mem_sdiff]
  by_cases hxA : x ∈ A
  · simp [hxA]
  · by_cases hxE : x ∈ E
    · simp [hxA, hxE]
    · simp [hxA, hxE, hy x hxE]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem restrict_eq_zero {A : Finset ι} (y : ι → 𝕜) : ∀ x ∉ A, restrict A y x = 0 :=
  fun _ hx => ite_eq_right hx

/-- The greedy vertices of the orderings of `E`. -/
def greedySet (f : Finset ι → 𝕜) (E : Finset ι) : Set (ι → 𝕜) :=
  {v | ∃ l : List ι, l.Nodup ∧ l.toFinset = E ∧ greedy f l = v}

/-- The greedy vertices of the orderings of `E` that start with the elements of `A`. -/
def greedySetFirst (f : Finset ι → 𝕜) (E A : Finset ι) : Set (ι → 𝕜) :=
  {v | ∃ l₁ l₂ : List ι, l₁.Nodup ∧ l₁.toFinset = A ∧ l₂.Nodup ∧ l₂.toFinset = E \ A ∧
    greedy f (l₁ ++ l₂) = v}

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem greedySetFirst_subset (f : Finset ι → 𝕜) {E A : Finset ι} (hA : A ⊆ E) :
    greedySetFirst f E A ⊆ greedySet f E := by
  rintro v ⟨l₁, l₂, h₁, e₁, h₂, e₂, rfl⟩
  refine ⟨l₁ ++ l₂, List.Nodup.append h₁ h₂ ?_, ?_, rfl⟩
  · rw [List.disjoint_iff_ne]
    rintro x hx y hy rfl
    have hx' : x ∈ A := by rw [← e₁]; exact List.mem_toFinset.2 hx
    have hy' : x ∈ E \ A := by rw [← e₂]; exact List.mem_toFinset.2 hy
    exact (mem_sdiff.1 hy').2 hx'
  · rw [List.toFinset_append, e₁, e₂, union_sdiff_of_subset hA]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem greedySet_add_subset (f : Finset ι → 𝕜) (E A : Finset ι) :
    greedySet f A + greedySet (contract f A) (E \ A) ⊆ greedySetFirst f E A := by
  rintro v ⟨v₁, ⟨l₁, h₁, e₁, rfl⟩, v₂, ⟨l₂, h₂, e₂, rfl⟩, rfl⟩
  exact ⟨l₁, l₂, h₁, e₁, h₂, e₂, by rw [greedy_append, e₁]⟩

/-- The split step: if the decomposition holds on smaller ground sets, a point tight on `A`
is a convex combination of greedy vertices of orderings starting with `A`. -/
theorem mem_convexHull_first_of_split {f : Finset ι → 𝕜} {E A : Finset ι} {y : ι → 𝕜}
    (hsupp : ∀ x ∉ E, y x = 0)
    (h₁ : restrict A y ∈ convexHull 𝕜 (greedySet f A))
    (h₂ : restrict (E \ A) y ∈ convexHull 𝕜 (greedySet (contract f A) (E \ A))) :
    y ∈ convexHull 𝕜 (greedySetFirst f E A) := by
  rw [← restrict_add_restrict y hsupp]
  refine convexHull_mono (greedySet_add_subset f E A) ?_
  rw [convexHull_add]
  exact Set.add_mem_add h₁ h₂

private theorem eq_of_forall_sum_le_isBase {f : Finset ι → 𝕜} {E : Finset ι} {y v : ι → 𝕜}
    (hy : IsBase f E y) (hv : IsBase f E v) (hsupp : ∀ x ∉ E, y x = 0) (hvsupp : ∀ x ∉ E, v x = 0)
    (hle : ∀ A ⊆ E, ∑ a ∈ A, y a ≤ ∑ a ∈ A, v a) : y = v := by
  funext x
  by_cases hx : x ∈ E
  · have h1 := hle {x} (singleton_subset_iff.2 hx)
    have h2 := hle (E.erase x) (erase_subset x E)
    have h3 := hy.2
    rw [← hv.2, ← add_sum_erase _ _ hx, ← add_sum_erase _ _ hx] at h3
    simp only [sum_singleton] at h1
    linarith
  · rw [hsupp x hx, hvsupp x hx]

private theorem exists_boundary_ray {f : Finset ι → 𝕜} {E : Finset ι} {y v : ι → 𝕜}
    (hy : IsBase f E y) (hsupp : ∀ x ∉ E, y x = 0) (hvB : IsBase f E v) (hvsupp : ∀ x ∉ E, v x = 0)
    (hCne : (E.powerset.filter fun A => ∑ a ∈ A, v a < ∑ a ∈ A, y a).Nonempty) :
    ∃ (A₀ : Finset ι) (t : 𝕜) (z : ι → 𝕜),
      A₀ ⊆ E ∧ A₀.Nonempty ∧ A₀ ≠ E ∧ 1 ≤ t ∧ IsBase f E z ∧ (∀ x ∉ E, z x = 0) ∧
      ∑ a ∈ A₀, z a = f A₀ - f ∅ ∧ y = v + t⁻¹ • (z - v) := by
  let C := E.powerset.filter fun A => ∑ a ∈ A, v a < ∑ a ∈ A, y a
  let ρ : Finset ι → 𝕜 := fun A =>
    (f A - f ∅ - ∑ a ∈ A, v a) / (∑ a ∈ A, y a - ∑ a ∈ A, v a)
  obtain ⟨A₀, hA₀C, hmin⟩ := C.exists_min_image ρ hCne
  have hA₀ := mem_filter.1 hA₀C
  have hA₀E : A₀ ⊆ E := mem_powerset.1 hA₀.1
  set t := ρ A₀
  have hρ1 : ∀ A ∈ C, 1 ≤ ρ A := by
    intro A hAC
    have hA := mem_filter.1 hAC
    have hpos : 0 < ∑ a ∈ A, y a - ∑ a ∈ A, v a := by linarith [hA.2]
    rw [le_div_iff₀ hpos]
    linarith [hy.1 A (mem_powerset.1 hA.1)]
  have ht1 : 1 ≤ t := hρ1 A₀ hA₀C
  set z : ι → 𝕜 := v + t • (y - v) with hz
  have hzsum : ∀ A : Finset ι, ∑ a ∈ A, z a = ∑ a ∈ A, v a + t * (∑ a ∈ A, y a - ∑ a ∈ A, v a) := by
    intro A
    simp only [hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, sum_sub_distrib]
  have hzB : IsBase f E z := by
    refine ⟨fun A hA => ?_, ?_⟩
    · rw [hzsum]
      by_cases hAC : A ∈ C
      · have hpos : 0 < ∑ a ∈ A, y a - ∑ a ∈ A, v a := by linarith [(mem_filter.1 hAC).2]
        have h1 : t * (∑ a ∈ A, y a - ∑ a ∈ A, v a) ≤ ρ A * (∑ a ∈ A, y a - ∑ a ∈ A, v a) :=
          mul_le_mul_of_nonneg_right (hmin A hAC) hpos.le
        have h2 : ρ A * (∑ a ∈ A, y a - ∑ a ∈ A, v a) = f A - f ∅ - ∑ a ∈ A, v a := by
          simp only [ρ]; field_simp
        linarith
      · have hle : ∑ a ∈ A, y a ≤ ∑ a ∈ A, v a := by
          by_contra h
          exact hAC (mem_filter.2 ⟨mem_powerset.2 hA, lt_of_not_ge h⟩)
        have : t * (∑ a ∈ A, y a - ∑ a ∈ A, v a) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith [hvB.1 A hA]
    · rw [hzsum, hy.2, hvB.2]; ring
  have hzsupp : ∀ x ∉ E, z x = 0 := fun x hx => by simp [hz, hsupp x hx, hvsupp x hx]
  have hpos0 : 0 < ∑ a ∈ A₀, y a - ∑ a ∈ A₀, v a := by linarith [hA₀.2]
  have hzt : ∑ a ∈ A₀, z a = f A₀ - f ∅ := by
    rw [hzsum]; simp only [t, ρ]; field_simp; ring
  have hA₀ne : A₀.Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro rfl; simp at hA₀
  have hA₀ne' : A₀ ≠ E := by
    rintro rfl; have := hA₀.2; rw [hy.2, hvB.2] at this; exact lt_irrefl _ this
  have hyeq : y = v + t⁻¹ • (z - v) := by
    funext x
    simp only [hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  exact ⟨A₀, t, z, hA₀E, hA₀ne, hA₀ne', ht1, hzB, hzsupp, hzt, hyeq⟩

/-- **Every point of the base polytope is a convex combination of greedy vertices**
(Edmonds, 1970), for `y` zero outside the ground set. -/
theorem mem_convexHull_greedy {f : Finset ι → 𝕜} (hf : IsSubmodular f) {E : Finset ι}
    {y : ι → 𝕜} (hy : IsBase f E y) (hsupp : ∀ x ∉ E, y x = 0) :
    y ∈ convexHull 𝕜 (greedySet f E) := by
  induction hn : E.card using Nat.strong_induction_on generalizing f E y with
  | _ n ih =>
  subst hn
  set l := E.toList
  have hlnd : l.Nodup := nodup_toList E
  have hlE : l.toFinset = E := toList_toFinset E
  set v := greedy f l
  have hvB : IsBase f E v := hlE ▸ isBase_greedy hf hlnd
  have hvS : v ∈ greedySet f E := ⟨l, hlnd, hlE, rfl⟩
  have hvsupp : ∀ x ∉ E, v x = 0 := fun x hx =>
    greedy_apply_of_notMem f (fun h => hx (hlE ▸ List.mem_toFinset.2 h))
  set C := E.powerset.filter fun A => ∑ a ∈ A, v a < ∑ a ∈ A, y a
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · have hle : ∀ A ⊆ E, ∑ a ∈ A, y a ≤ ∑ a ∈ A, v a := fun A hA => by
      by_contra h
      have : A ∈ C := mem_filter.2 ⟨mem_powerset.2 hA, lt_of_not_ge h⟩
      rw [hCe] at this; exact notMem_empty _ this
    rw [eq_of_forall_sum_le_isBase hy hvB hsupp hvsupp hle]
    exact subset_convexHull 𝕜 _ hvS
  · obtain ⟨A₀, t, z, hA₀E, hA₀ne, hA₀ne', ht1, hzB, hzsupp, hzt, hyeq⟩ :=
      exists_boundary_ray hy hsupp hvB hvsupp hCne
    have hc1 : A₀.card < E.card := card_lt_card (ssubset_of_subset_of_ne hA₀E hA₀ne')
    have hc2 : (E \ A₀).card < E.card := by
      rw [card_sdiff_of_subset hA₀E]
      have := hA₀ne.card_pos
      omega
    have hz1 := ih _ hc1 hf (isBase_restrict_of_tight hzB hA₀E hzt) (restrict_eq_zero _) rfl
    have hz2 := ih _ hc2 (isSubmodular_contract hf A₀) (isBase_contract_of_tight hzB hA₀E hzt)
      (restrict_eq_zero _) rfl
    have hzH : z ∈ convexHull 𝕜 (greedySet f E) :=
      convexHull_mono (greedySetFirst_subset f hA₀E)
        (mem_convexHull_first_of_split hzsupp hz1 hz2)
    rw [hyeq]
    refine (convex_convexHull 𝕜 _).add_smul_mem (subset_convexHull 𝕜 _ hvS) ?_
      ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ ht1⟩
    simpa using hzH

/-- **The version that keeps a tight set first.** If `y` is in the base polytope and tight on
`A ⊆ E`, it is a convex combination of greedy vertices of orderings of `E` that start with the
elements of `A`. -/
theorem mem_convexHull_greedy_append {f : Finset ι → 𝕜} (hf : IsSubmodular f) {E A : Finset ι}
    {y : ι → 𝕜} (hy : IsBase f E y) (hsupp : ∀ x ∉ E, y x = 0) (hA : A ⊆ E)
    (ht : ∑ a ∈ A, y a = f A - f ∅) :
    y ∈ convexHull 𝕜 (greedySetFirst f E A) :=
  mem_convexHull_first_of_split hsupp
    (mem_convexHull_greedy hf (isBase_restrict_of_tight hy hA ht) (restrict_eq_zero _))
    (mem_convexHull_greedy (isSubmodular_contract hf A) (isBase_contract_of_tight hy hA ht)
      (restrict_eq_zero _))

end BasePolytope
