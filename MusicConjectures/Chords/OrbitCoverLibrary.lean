module

public import MusicConjectures.Chords.OrbitCover
public import KnownResults.Analysis.Fourier.ZModPeriodicSet
public import KnownResultsPaperLib.Combinatorics.Additive.IntervalVector
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.DowkerTheorem

/-!
# Orbit covers against the libraries: nerve, multipliers, periods, interval content

`OrbitCover.lean` defines the cover of a chord, its faces and its affine maps in the smallest way
that can be computed with. This file ties each of them to the notion a library already has, so
that the library's theorems apply (PaperLib is AI-written and only agent-reviewed; the statements
used were read):

* `mem_nerve_iff_isFace` : the faces are those of PaperLib's `AbstractSimplicialComplex.nerve` of
  the family of translates (`PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean`).
* `IsDifferenceSetMultiplier.affineEquiv_self` : a multiplier of `A` in PaperLib's sense
  (`PaperLib/Combinatorics/BlockDesign/DifferenceSet.lean`) is an affine map of `A` onto itself.
* `translate_eq_self_iff_dft` : a chord is its own translate by `t` exactly when its Fourier
  transform vanishes off the frequencies killed by `t` (`ZMod.vadd_finset_eq_self_iff_dft`,
  E. Amiot, *Music Through Fourier Space*, Springer, 2016, Theorem 3.28, p. 67).
* `translate_injective_of_coprime`, `card_orbitCover_of_coprime` : when the number of degrees and
  the size of the chord are coprime (a **primitive** cover: D. Flieder, *A theory of scales and
  orbit covers*, arXiv:2604.02373, Definition 3.2, p. 9) the translates are all different: the
  cover has `n` chords, one transposition between any two.
* `isFace_pair_iff`, `isFace_pair_iff_intervalClassCount` : two chords of the cover share a degree
  exactly when their indices differ by an interval present in the chord, that is when the
  interval-class count of `KnownResultsPaperLib/Combinatorics/Additive/IntervalVector.lean` is positive.
* `coverRel`, `mem_dowkerLeft_coverRel`, `mem_dowkerRight_coverRel`, `nerveHomologyIso` : the
  nerve (chords as points, joined when they share a degree) and the **chord complex** (degrees as
  points, joined when they lie in one chord: for triads, the picture of a Tonnetz) are the two
  complexes of one relation, "the degree `x` lies in the chord of index `i`", so they have the same
  homology: C. H. Dowker, "Homology groups of relations", Ann. of Math. 56 (1952), 84–95,
  doi:10.2307/1969768, Theorem 1, as proved in PaperLib (`dowkerHomologyOrderFreeIso`,
  `PaperLib/AlgebraicTopology/SimplicialComplex/DowkerTheorem.lean`).
-/

@[expose] public section

namespace OrbitCover

open Finset
open scoped Pointwise

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The faces of PaperLib's nerve of the family of translates of a chord are the nonempty sets of
indices that are faces here. -/
theorem mem_nerve_iff_isFace {A s : Finset (ZMod n)}
    (hA : ∀ i : ZMod n, ((translate i A : Finset (ZMod n)) : Set (ZMod n)).Nonempty) :
    s ∈ AbstractSimplicialComplex.nerve (fun i : ZMod n => ((translate i A : Finset (ZMod n)) :
      Set (ZMod n))) hA ↔ s.Nonempty ∧ IsFace A s := by
  rw [AbstractSimplicialComplex.mem_nerve_iff]
  refine and_congr Iff.rfl (exists_congr fun x => ?_)
  simp only [Set.mem_iInter, Finset.mem_coe]

omit [NeZero n] in
theorem translate_translate (i j : ZMod n) (A : Finset (ZMod n)) :
    translate j (translate i A) = translate (i + j) A := by
  ext x; simp only [mem_translate]; rw [sub_sub, add_comm j i]

omit [NeZero n] in
@[simp] theorem translate_zero (A : Finset (ZMod n)) : translate 0 A = A := by
  ext x; simp

/-- A multiplier of `A` in PaperLib's sense gives an affine map of `A` onto itself. -/
theorem _root_.Finset.IsDifferenceSetMultiplier.affineEquiv_self {φ : ZMod n ≃+ ZMod n}
    {A : Finset (ZMod n)} (h : A.IsDifferenceSetMultiplier φ) : AffineEquiv A A := by
  obtain ⟨g, hg⟩ := h
  have hmul : ∀ x, φ x = φ 1 * x := fun x => addMonoidHom_apply φ.toAddMonoidHom x
  refine ⟨φ 1, φ.symm 1, -g, by rw [← hmul]; simp, ?_⟩
  have : A.image (fun x => φ 1 * x + -g) = translate (-g) (A.image φ) := by
    ext y
    simp only [translate, mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨φ a, ⟨a, ha, rfl⟩, by rw [hmul a]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by rw [hmul a]⟩
  rw [this, hg]
  change translate (-g) (translate g A) = A
  rw [translate_translate]; simp

/-- A chord is its own translate by `t` exactly when its Fourier transform is zero at every
frequency `k` with `t * k ≠ 0`. -/
theorem translate_eq_self_iff_dft (A : Finset (ZMod n)) (t : ZMod n) :
    translate t A = A ↔
      ∀ k, ZMod.dft ((A : Set (ZMod n)).indicator (1 : ZMod n → ℂ)) k ≠ 0 → t * k = 0 := by
  rw [translate_eq_vadd]; exact ZMod.vadd_finset_eq_self_iff_dft A t

omit [NeZero n] in
/-- When the size of the chord is coprime to the number of degrees, only the translation by 0
fixes the chord: add up the degrees of the chord on both sides. -/
theorem eq_zero_of_translate_eq_self {A : Finset (ZMod n)} (h : A.card.Coprime n) {k : ZMod n}
    (hk : translate k A = A) : k = 0 := by
  have hsum : ∑ x ∈ translate k A, x = ∑ a ∈ A, a + A.card • k := by
    unfold translate
    rw [sum_image (fun a _ b _ hab => add_right_cancel hab), sum_add_distrib, sum_const]
  rw [hk] at hsum
  have h0 : (A.card : ZMod n) * k = 0 := by
    have : A.card • k = 0 := by
      have h2 : ∑ a ∈ A, a + A.card • k = ∑ a ∈ A, a + 0 := by rw [add_zero]; exact hsum.symm
      exact add_left_cancel h2
    simpa [nsmul_eq_mul] using this
  have hu : IsUnit (A.card : ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr h
  exact (hu.mul_right_eq_zero).mp h0

omit [NeZero n] in
/-- The translates of a chord whose size is coprime to the number of degrees are all different. -/
theorem translate_injective_of_coprime {A : Finset (ZMod n)} (h : A.card.Coprime n) :
    Function.Injective fun i : ZMod n => translate i A := by
  intro i j hij
  have : translate (i - j) A = A := by
    have h1 : translate (-j) (translate i A) = translate (-j) (translate j A) := by
      change translate i A = translate j A at hij; rw [hij]
    rw [translate_translate, translate_translate] at h1
    simpa [sub_eq_add_neg] using h1
  exact sub_eq_zero.mp (eq_zero_of_translate_eq_self h this)

/-- A primitive cover has as many chords as there are degrees. -/
theorem card_orbitCover_of_coprime {A : Finset (ZMod n)} (h : A.card.Coprime n) :
    (orbitCover A).card = n := by
  rw [orbitCover, card_image_of_injective _ (translate_injective_of_coprime h), card_univ,
    ZMod.card]

omit [NeZero n] in
/-- Two chords of the cover share a degree exactly when their indices differ by an interval
between two degrees of the chord. -/
theorem isFace_pair_iff {A : Finset (ZMod n)} {i j : ZMod n} :
    IsFace A {i, j} ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = j - i := by
  constructor
  · rintro ⟨x, hx⟩
    have hi := hx i (by simp)
    have hj := hx j (by simp)
    rw [mem_translate] at hi hj
    exact ⟨x - i, hi, x - j, hj, by ring⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨a + i, fun k hk => ?_⟩
    rw [mem_translate]
    rcases mem_insert.mp hk with rfl | hk
    · simpa using ha
    · rw [mem_singleton.mp hk]
      have : a + i - j = b := by linear_combination hab
      rwa [this]

omit [NeZero n] in
/-- Two different chords of the cover share a degree exactly when the chord holds the interval
between their indices: the interval-class count of the chord at `j - i` is positive. -/
theorem isFace_pair_iff_intervalClassCount {A : Finset (ZMod n)} {i j : ZMod n} (hij : i ≠ j) :
    IsFace A {i, j} ↔ 0 < A.intervalClassCount (j - i) := by
  rw [isFace_pair_iff, Finset.intervalClassCount, card_pos]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    have hne : a ≠ b := fun h => hij (by
      rw [h, sub_self] at hab; exact (sub_eq_zero.mp hab.symm).symm)
    refine ⟨{a, b}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩,
      a, by simp, b, by simp, hab⟩⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [mem_singleton.mp hx]; exact hb
  · rintro ⟨t, ht⟩
    obtain ⟨ht, a, ha, b, hb, hab⟩ := mem_filter.mp ht
    have hsub := (mem_powersetCard.mp ht).1
    exact ⟨a, hsub ha, b, hsub hb, hab⟩

/-! ### The nerve and the chord complex: Dowker's theorem -/

/-- The relation between an index `i` and a degree `x`: `x` lies in the translate of `A` by
`i`. -/
def coverRel (A : Finset (ZMod n)) : SetRel (ZMod n) (ZMod n) :=
  {p | p.2 ∈ translate p.1 A}

omit [NeZero n] in
/-- On the side of the indices, the complex of the relation is the nerve of the cover. -/
theorem mem_dowkerLeft_coverRel {A s : Finset (ZMod n)} :
    s ∈ (PreAbstractSimplicialComplex.dowkerLeft (coverRel A)).faces ↔
      s.Nonempty ∧ IsFace A s := Iff.rfl

omit [NeZero n] in
/-- On the side of the degrees, the complex of the relation is the chord complex: its faces are
the nonempty sets of degrees that lie in one chord of the cover. -/
theorem mem_dowkerRight_coverRel {A s : Finset (ZMod n)} :
    s ∈ (PreAbstractSimplicialComplex.dowkerRight (coverRel A)).faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ translate i A := Iff.rfl

/-- **The nerve and the chord complex have the same homology**, in every degree and over every
ring of coefficients. -/
noncomputable def nerveHomologyIso (R : Type*) [Ring R] (A : Finset (ZMod n)) (k : ℕ) :
    PreAbstractSimplicialComplex.precomplexHomologyOrderFree R
        (PreAbstractSimplicialComplex.dowkerLeft (coverRel A)) k ≅
      PreAbstractSimplicialComplex.precomplexHomologyOrderFree R
        (PreAbstractSimplicialComplex.dowkerRight (coverRel A)) k :=
  PreAbstractSimplicialComplex.dowkerHomologyOrderFreeIso R (coverRel A) k

end OrbitCover
