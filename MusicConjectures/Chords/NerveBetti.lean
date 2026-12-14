module

public import MusicConjectures.Chords.OrbitCoverLibrary
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.Hypertree
public import PaperLib.AlgebraicTopology.SimplicialComplex.ChessboardHomology
import all TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Euler characteristic and Betti numbers of the two triad nerves on 7 degrees

D. Flieder, *A theory of scales and orbit covers*, arXiv:2604.02373, §4 (pp. 11–14): the nerve
of the cover of a 7-note scale by the transpositions of a triad is one of two complexes, that of
the stacked thirds `{0, 2, 4}` (`tertian`) and that of `{0, 1, 3}` (`cluster`).

The complex is PaperLib's `AbstractSimplicialComplex.nerve` of the family of chords, and its
Betti numbers are PaperLib's `bettiNumber` (the dimensions of simplicial homology over a division
ring). PaperLib is written by AI and reviewed by agents; the statements used are named below.

* `coverNerve` : the nerve of the cover of a chord, as a PaperLib complex.
* `faceCount_coverNerve` : its faces of each size are counted by `faceCount` of `OrbitCover.lean`.
* `eulerChar_tertian`, `eulerChar_cluster` : Euler characteristics `0` and `-7`.
* `ker_boundary_eq_bot_of_free` : a complex whose top cells each have a face in no other top cell
  has no top cycle.
* `betti_tertian`, `betti_cluster` : **the Betti numbers are 1, 1, 0 and 1, 8, 0**, over every
  division ring. From PaperLib: `bettiNumber_zero_eq_one_of_oneSkeleton_connected` (one piece),
  `bettiNumber_top_eq_finrank_ker` (dimension 2), `eulerChar_eq_sum_bettiNumber` (dimension 1).
-/

@[expose] public section

open Finset

namespace OrbitCover

variable {n : ℕ}

theorem translate_nonempty {A : Finset (ZMod n)} (hA : A.Nonempty) (i : ZMod n) :
    ((translate i A : Finset (ZMod n)) : Set (ZMod n)).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨a + i, by simpa using ha⟩

/-- The nerve of the cover of the chord `A`: its points are the indices of the chords `A + i`,
and a set of indices is a face when the chords have a common degree. -/
noncomputable def coverNerve (A : Finset (ZMod n)) (hA : A.Nonempty) :
    AbstractSimplicialComplex (ZMod n) :=
  AbstractSimplicialComplex.nerve
    (fun i : ZMod n => ((translate i A : Finset (ZMod n)) : Set (ZMod n))) (translate_nonempty hA)

theorem mem_coverNerve {A : Finset (ZMod n)} (hA : A.Nonempty) {s : Finset (ZMod n)} :
    s ∈ coverNerve A hA ↔ s.Nonempty ∧ IsFace A s :=
  mem_nerve_iff_isFace _

/-- A face has at most as many chords as the chord has notes. -/
theorem card_le_of_mem_coverNerve {A : Finset (ZMod n)} (hA : A.Nonempty) {s : Finset (ZMod n)}
    (hs : s ∈ coverNerve A hA) : s.card ≤ A.card := by
  obtain ⟨x, hx⟩ := isFace_iff_subset.mp ((mem_coverNerve hA).mp hs).2
  exact (card_le_card hx).trans card_image_le

variable [NeZero n]

/-- PaperLib's count of the faces with `k + 1` points is the count of `OrbitCover.lean`. -/
theorem faceCount_coverNerve (A : Finset (ZMod n)) (hA : A.Nonempty) (k : ℕ) :
    (coverNerve A hA).faceCount k = faceCount A (k + 1) := by
  have h : {σ : Finset (ZMod n) | σ ∈ (coverNerve A hA).toPreAbstractSimplicialComplex ∧
      σ.card = k + 1} = ((univ.powersetCard (k + 1)).filter (IsFace A) : Finset _) := by
    ext σ
    simp only [Set.mem_ofPred_eq, coe_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hσ, hc⟩
      exact ⟨hc, ((mem_coverNerve hA).mp hσ).2⟩
    · rintro ⟨hc, hf⟩
      exact ⟨(mem_coverNerve hA).mpr ⟨card_pos.mp (by omega), hf⟩, hc⟩
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, h,
    Set.ncard_coe_finset, faceCount]

/-- The Euler characteristic of the nerve of a triad's cover, from its face counts. -/
theorem eulerChar_coverNerve_triad (A : Finset (ZMod n)) (hA : A.Nonempty) (h3 : A.card = 3) :
    (coverNerve A hA).eulerChar = (faceCount A 1 : ℤ) - faceCount A 2 + faceCount A 3 := by
  rw [AbstractSimplicialComplex.eulerChar_eq_sum_faceCount (d := 3) (Set.toFinite _)
    (fun σ hσ => h3 ▸ card_le_of_mem_coverNerve hA hσ)]
  simp only [sum_range_succ, range_zero, sum_empty, faceCount_coverNerve]
  ring

theorem tertian_nonempty : tertian.Nonempty := by decide
theorem cluster_nonempty : cluster.Nonempty := by decide

/-- The nerve of the seven triads of stacked thirds has Euler characteristic `7 - 14 + 7 = 0`. -/
theorem eulerChar_tertian : (coverNerve tertian tertian_nonempty).eulerChar = 0 := by
  rw [eulerChar_coverNerve_triad _ _ (by decide)]
  obtain ⟨h1, h2, h3, -⟩ := faceCount_tertian
  rw [h1, h2, h3]; norm_num

/-- The nerve of the cover of `{0, 1, 3}` has Euler characteristic `7 - 21 + 7 = -7`. -/
theorem eulerChar_cluster : (coverNerve cluster cluster_nonempty).eulerChar = -7 := by
  rw [eulerChar_coverNerve_triad _ _ (by decide)]
  obtain ⟨h1, h2, h3, -⟩ := faceCount_cluster
  rw [h1, h2, h3]; norm_num

/-- The order of the degrees `0 < 1 < … < 6`, which PaperLib's chain complex needs to fix signs;
the Betti numbers do not depend on it. -/
local instance : LinearOrder (ZMod 7) := inferInstanceAs (LinearOrder (Fin 7))

/-- A complex in which every cell of dimension `m + 1` has a face lying in no other such cell
has no cycle in that dimension: the boundary map is one-to-one. -/
theorem ker_boundary_eq_bot_of_free {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (R : Type*) [Ring R] (m : ℕ)
    (h : ∀ c : K.RealizationCell (m + 1), ∃ d : K.RealizationCell m, d.1.1 ⊆ c.1.1 ∧
      ∀ c' : K.RealizationCell (m + 1), d.1.1 ⊆ c'.1.1 → c' = c) :
    LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) R m) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  ext c
  obtain ⟨d, hdc, hfree⟩ := h c
  obtain ⟨j, rfl⟩ := (c.exists_face_eq_iff_subset d).mpr hdc
  have h0 : (TauCeti.OrderedSimplicialChain.boundary (K := K) R m z) (c.face j) = 0 := by
    rw [LinearMap.mem_ker.mp hz]; rfl
  rw [TauCeti.OrderedSimplicialChain.boundary, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finset.sum_eq_single c] at h0
  · rw [Finsupp.smul_apply, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
      smul_eq_mul] at h0
    have hu : (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have := congrArg (· * (-1 : R) ^ (j : ℕ)) h0
    simp only [mul_assoc, hu, mul_one, zero_mul] at this
    simpa using this
  · intro c' _ hc'
    rw [Finsupp.smul_apply,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R c' (c.face j)
        (fun hsub => hc' (hfree c' hsub)), smul_zero]
  · intro hc
    rw [Finsupp.notMem_support_iff.mp hc, zero_smul, Finsupp.zero_apply]

/-- In both nerves every triangle has an edge that lies in no other triangle. -/
theorem free_edge_seven : ∀ A ∈ ({tertian, cluster} : Finset (Finset (ZMod 7))),
    ∀ σ ∈ (univ : Finset (ZMod 7)).powersetCard 3, IsFace A σ →
      ∃ e ∈ (univ : Finset (ZMod 7)).powersetCard 2, IsFace A e ∧ e ⊆ σ ∧
        ∀ τ ∈ (univ : Finset (ZMod 7)).powersetCard 3, IsFace A τ → e ⊆ τ → τ = σ := by
  decide +kernel

/-- The nerves of the two triads on 7 degrees have no homology in dimension 2. -/
theorem bettiNumber_two_eq_zero {A : Finset (ZMod 7)} (hA : A.Nonempty) (h3 : A.card = 3)
    (hmem : A ∈ ({tertian, cluster} : Finset (Finset (ZMod 7)))) (𝔽 : Type*) [DivisionRing 𝔽] :
    (coverNerve A hA).bettiNumber 𝔽 2 = 0 := by
  rw [AbstractSimplicialComplex.bettiNumber_top_eq_finrank_ker (coverNerve A hA) 𝔽 (d := 1)
    (fun σ hσ => (card_le_of_mem_coverNerve hA hσ).trans (by omega))]
  rw [ker_boundary_eq_bot_of_free, finrank_bot]
  intro c
  have hc := (mem_coverNerve hA).mp c.1.2
  obtain ⟨e, he, hfe, hsub, huniq⟩ := free_edge_seven A hmem c.1.1
    (mem_powersetCard.mpr ⟨subset_univ _, c.2⟩) hc.2
  have hecard := (mem_powersetCard.mp he).2
  refine ⟨⟨⟨e, (mem_coverNerve hA).mpr ⟨card_pos.mp (by omega), hfe⟩⟩, hecard⟩, hsub, ?_⟩
  intro c' hc'
  exact AbstractSimplicialComplex.RealizationCell.ext (huniq c'.1.1
    (mem_powersetCard.mpr ⟨subset_univ _, c'.2⟩) ((mem_coverNerve hA).mp c'.1.2).2 hc')

/-- Both nerves are in one piece: the chord at index `i` shares a degree with the chord at
index `i + s`, for a step `s` whose multiples are all the indices. -/
theorem bettiNumber_zero_eq_one {A : Finset (ZMod 7)} (hA : A.Nonempty) (s : ZMod 7)
    (hs : ∀ i : ZMod 7, i ≠ i + s ∧ IsFace A {i, i + s})
    (hgen : ∀ i : ZMod 7, ∃ k : ℕ, i = k * s) (𝔽 : Type*) [DivisionRing 𝔽] :
    (coverNerve A hA).bettiNumber 𝔽 0 = 1 := by
  apply AbstractSimplicialComplex.bettiNumber_zero_eq_one_of_oneSkeleton_connected
  have hadj : ∀ i : ZMod 7, (coverNerve A hA).oneSkeleton.Adj i (i + s) := by
    intro i
    rw [AbstractSimplicialComplex.oneSkeleton_adj_iff]
    refine ⟨(hs i).1, {i, i + s}, (mem_coverNerve hA).mpr ⟨by simp, (hs i).2⟩, by simp⟩
  have hreach : ∀ k : ℕ, (coverNerve A hA).oneSkeleton.Reachable 0 ((k : ZMod 7) * s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := (hadj ((k : ZMod 7) * s)).reachable
      have e : ((k + 1 : ℕ) : ZMod 7) * s = (k : ZMod 7) * s + s := by push_cast; ring
      rw [e]; exact ih.trans this
  refine ⟨fun u v => ?_⟩
  obtain ⟨k, rfl⟩ := hgen u
  obtain ⟨l, rfl⟩ := hgen v
  exact (hreach k).symm.trans (hreach l)

theorem step_tertian : (∀ i : ZMod 7, i ≠ i + 2 ∧ IsFace tertian {i, i + 2}) ∧
    ∀ i : ZMod 7, ∃ k ∈ Finset.range 7, i = (k : ZMod 7) * 2 := by decide +kernel

theorem step_cluster : (∀ i : ZMod 7, i ≠ i + 1 ∧ IsFace cluster {i, i + 1}) ∧
    ∀ i : ZMod 7, ∃ k ∈ Finset.range 7, i = (k : ZMod 7) * 1 := by decide +kernel

/-- **Betti numbers of the nerve of the seven triads of stacked thirds: 1, 1, 0.** One piece and
one loop, as for a band closed on itself; over every division ring. -/
theorem betti_tertian (𝔽 : Type*) [DivisionRing 𝔽] :
    (coverNerve tertian tertian_nonempty).bettiNumber 𝔽 0 = 1 ∧
      (coverNerve tertian tertian_nonempty).bettiNumber 𝔽 1 = 1 ∧
      (coverNerve tertian tertian_nonempty).bettiNumber 𝔽 2 = 0 := by
  have h0 := bettiNumber_zero_eq_one tertian_nonempty 2 step_tertian.1
    (fun i => (step_tertian.2 i).imp fun k hk => hk.2) 𝔽
  have h2 := bettiNumber_two_eq_zero tertian_nonempty (by decide) (by decide) 𝔽
  have h := AbstractSimplicialComplex.eulerChar_eq_sum_bettiNumber
    (K := coverNerve tertian tertian_nonempty) 𝔽 (d := 3)
    (fun σ hσ => (card_le_of_mem_coverNerve tertian_nonempty hσ).trans (by decide))
  rw [eulerChar_tertian] at h
  simp only [sum_range_succ, range_zero, sum_empty, h0, h2] at h
  refine ⟨h0, ?_, h2⟩
  norm_num at h
  omega

/-- **Betti numbers of the nerve of the cover of `{0, 1, 3}`: 1, 8, 0.** One piece and eight
independent loops; over every division ring. -/
theorem betti_cluster (𝔽 : Type*) [DivisionRing 𝔽] :
    (coverNerve cluster cluster_nonempty).bettiNumber 𝔽 0 = 1 ∧
      (coverNerve cluster cluster_nonempty).bettiNumber 𝔽 1 = 8 ∧
      (coverNerve cluster cluster_nonempty).bettiNumber 𝔽 2 = 0 := by
  have h0 := bettiNumber_zero_eq_one cluster_nonempty 1 step_cluster.1
    (fun i => (step_cluster.2 i).imp fun k hk => hk.2) 𝔽
  have h2 := bettiNumber_two_eq_zero cluster_nonempty (by decide) (by decide) 𝔽
  have h := AbstractSimplicialComplex.eulerChar_eq_sum_bettiNumber
    (K := coverNerve cluster cluster_nonempty) 𝔽 (d := 3)
    (fun σ hσ => (card_le_of_mem_coverNerve cluster_nonempty hσ).trans (by decide))
  rw [eulerChar_cluster] at h
  simp only [sum_range_succ, range_zero, sum_empty, h0, h2] at h
  refine ⟨h0, ?_, h2⟩
  norm_num at h
  omega

end OrbitCover
