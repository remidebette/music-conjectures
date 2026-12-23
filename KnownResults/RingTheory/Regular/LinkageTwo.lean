module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.LinearCombination
public import TauCeti.RingTheory.Regular.Pair

/-!
# Linkage of complete intersections of length two

Let `R` be a commutative ring, `x₁, x₂` and `y₁, y₂` elements with `y = A x` for a `2 × 2`
matrix `A = [[a, b], [c, d]]` (that is `y₁ = a x₁ + b x₂`, `y₂ = c x₁ + d x₂`), and
`Δ = det A = a d − b c`. If `y₁, y₂` is a regular sequence, the ideal `(y)` and its colon ideals
are tied by `Δ`:

* `RingTheory.Sequence.IsWeaklyRegular.colon_span_pair_insert_det`:
  `(y) : ((y) + (Δ)) = (x)`;
* `RingTheory.Sequence.IsWeaklyRegular.colon_span_pair_eq`: if `x₁, x₂` is also a regular
  sequence, `(y) : (x) = (y) + (Δ)`.

Here a regular sequence is Mathlib's weakly regular sequence on `R`
(`RingTheory.Sequence.IsWeaklyRegular R [y₁, y₂]`): `y₁` is a non-zero-divisor and `y₂` is a
non-zero-divisor modulo `y₁`. The quotient need not be nonzero.

**Source.** A.-M. Simon, J. R. Strooker, "Complete intersections of dimension zero: variations
on a theme of Wiebe", arXiv:math/0703880 (2007), Proposition 1.2 p. 4, for sequences of any
length `n` and `y` completely sequent (which a regular sequence is). A published form:
H. Wiebe, "Über homologische Invarianten lokaler Ringe", Math. Ann. 179 (1969) 257–274, Satz 2.

**How the Lean differs.** Only `n = 2`, with the matrix written by its entries, and the first
identity asks for `x` to be regular as well (the source needs only `y`); the second needs only
`y`. The proofs are direct, with the adjugate of `A` and the relations of a regular pair
(`p y₁ + q y₂ = 0` forces `(p, q) = t (y₂, −y₁)`), instead of the Koszul complexes of the source.
-/

@[expose] public section

namespace RingTheory.Sequence.IsWeaklyRegular

open Pointwise

variable {R : Type*} [CommRing R] {x₁ x₂ y₁ y₂ a b c d : R}

/-- The relations of a weakly regular pair: `p y₁ + q y₂ = 0` forces `p = t y₂`, `q = −t y₁`. -/
theorem exists_eq_of_mul_add_mul_eq_zero (h : IsWeaklyRegular R [y₁, y₂]) {p q : R}
    (hpq : p * y₁ + q * y₂ = 0) : ∃ t, p = t * y₂ ∧ q = -(t * y₁) := by
  have h₁ : IsSMulRegular R y₁ := ((isWeaklyRegular_cons_iff R y₁ [y₂]).1 h).1
  have h₂ : IsSMulRegular (QuotSMulTop y₁ R) y₂ :=
    (isWeaklyRegular_singleton_iff _ y₂).1 ((isWeaklyRegular_cons_iff R y₁ [y₂]).1 h).2
  have hq : -q ∈ y₁ • (⊤ : Submodule R R) :=
    TauCeti.isSMulRegular_quotSMulTop_iff.1 h₂ (-q) p (by
      simp only [smul_eq_mul]; linear_combination hpq)
  obtain ⟨t, -, ht⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hq
  simp only [smul_eq_mul] at ht
  refine ⟨t, h₁ ?_, by linear_combination ht⟩
  simp only [smul_eq_mul]
  linear_combination hpq - y₂ * ht

/-- **Linkage, second half** (Simon–Strooker, Prop. 1.2 p. 4, for `n = 2`): if `y = A x` with
`y` a regular pair, then `(y) : ((y) + (det A)) = (x)`. -/
theorem colon_span_pair_insert_det (h : IsWeaklyRegular R [y₁, y₂])
    (h₁ : y₁ = a * x₁ + b * x₂) (h₂ : y₂ = c * x₁ + d * x₂) :
    (Ideal.span {y₁, y₂}).colon (Ideal.span {y₁, y₂, a * d - b * c} : Set R) =
      Ideal.span {x₁, x₂} := by
  have hy₁ : IsSMulRegular R y₁ := ((isWeaklyRegular_cons_iff R y₁ [y₂]).1 h).1
  rw [Ideal.colon_span]
  ext r
  simp only [Submodule.mem_colon, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, smul_eq_mul, Ideal.mem_span_pair]
  constructor
  · rintro ⟨-, -, e, f, hef⟩
    -- `r Δ x₁ = r (d y₁ − b y₂)` and `r Δ x₂ = r (a y₂ − c y₁)` give two relations of `y`.
    obtain ⟨t₁, -, ht₁⟩ := h.exists_eq_of_mul_add_mul_eq_zero
      (p := r * d - x₁ * e) (q := -(r * b) - x₁ * f) (by
        rw [h₁, h₂] at hef ⊢; linear_combination (-x₁) * hef)
    obtain ⟨t₂, -, ht₂⟩ := h.exists_eq_of_mul_add_mul_eq_zero
      (p := -(r * c) - x₂ * e) (q := r * a - x₂ * f) (by
        rw [h₁, h₂] at hef ⊢; linear_combination (-x₂) * hef)
    refine ⟨-t₂, t₁, hy₁ ?_⟩
    simp only [smul_eq_mul]
    rw [h₁] at ht₁ ht₂ ⊢
    linear_combination x₂ * ht₁ - x₁ * ht₂
  · rintro ⟨p, q, rfl⟩
    refine ⟨⟨p * x₁ + q * x₂, 0, by ring⟩, ⟨0, p * x₁ + q * x₂, by ring⟩,
      p * d - q * c, q * a - p * b, ?_⟩
    rw [h₁, h₂]; ring

/-- **Linkage, first half** (Simon–Strooker, Prop. 1.2 p. 4, for `n = 2`, here with `x` regular
too): if `y = A x` with `x` and `y` regular pairs, then `(y) : (x) = (y) + (det A)`. -/
theorem colon_span_pair_eq (h : IsWeaklyRegular R [y₁, y₂]) (hx : IsWeaklyRegular R [x₁, x₂])
    (h₁ : y₁ = a * x₁ + b * x₂) (h₂ : y₂ = c * x₁ + d * x₂) :
    (Ideal.span {y₁, y₂}).colon (Ideal.span {x₁, x₂} : Set R) =
      Ideal.span {y₁, y₂, a * d - b * c} := by
  have hx₁ : IsSMulRegular R x₁ := ((isWeaklyRegular_cons_iff R x₁ [x₂]).1 hx).1
  rw [Ideal.colon_span]
  ext r
  simp only [Submodule.mem_colon, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, smul_eq_mul, Ideal.mem_span_pair]
  constructor
  · rintro ⟨⟨b₁₁, b₁₂, hb₁⟩, ⟨b₂₁, b₂₂, hb₂⟩⟩
    -- `x₂ (r x₁) − x₁ (r x₂) = 0` is a relation of `y`, with parameter `s`.
    obtain ⟨s, hs₁, hs₂⟩ := h.exists_eq_of_mul_add_mul_eq_zero
      (p := x₂ * b₁₁ - x₁ * b₂₁) (q := x₂ * b₁₂ - x₁ * b₂₂) (by
        linear_combination x₂ * hb₁ - x₁ * hb₂)
    -- After removing `s` times the adjugate, `x₂ B'₁ⱼ = x₁ B'₂ⱼ`, so `B'₁ⱼ = x₁ tⱼ`.
    have key (u v : R) (huv : x₂ * u - x₁ * v = 0) : ∃ t, u = x₁ * t := by
      have hx₂ : IsSMulRegular (QuotSMulTop x₁ R) x₂ :=
        (isWeaklyRegular_singleton_iff _ x₂).1 ((isWeaklyRegular_cons_iff R x₁ [x₂]).1 hx).2
      obtain ⟨t, -, ht⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
        (TauCeti.isSMulRegular_quotSMulTop_iff.1 hx₂ u v (by
          simp only [smul_eq_mul]; linear_combination -huv))
      exact ⟨t, by simpa only [smul_eq_mul, eq_comm] using ht⟩
    obtain ⟨t₁, ht₁⟩ := key (b₁₁ - s * d) (b₂₁ + s * c) (by
      rw [h₂] at hs₁; linear_combination hs₁)
    obtain ⟨t₂, ht₂⟩ := key (b₁₂ + s * b) (b₂₂ - s * a) (by
      rw [h₁] at hs₂; linear_combination hs₂)
    -- Then `(r − s Δ) x₁ = x₁ (t₁ y₁ + t₂ y₂)`.
    have hr : r = t₁ * y₁ + t₂ * y₂ + s * (a * d - b * c) := hx₁ (by
      simp only [smul_eq_mul]
      rw [h₁, h₂] at hb₁ ⊢
      linear_combination -hb₁ + (a * x₁ + b * x₂) * ht₁ + (c * x₁ + d * x₂) * ht₂)
    rw [hr]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_ <;>
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · intro hr
    have hle : Ideal.span {y₁, y₂, a * d - b * c} ≤
        (Ideal.span {y₁, y₂}).colon (Ideal.span {x₁, x₂} : Set R) := by
      rw [Ideal.span_le]
      rintro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      simp only [SetLike.mem_coe, Ideal.colon_span, Submodule.mem_colon, Set.mem_insert_iff,
        Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, smul_eq_mul, Ideal.mem_span_pair]
      rcases hu with rfl | rfl | rfl
      · exact ⟨⟨x₁, 0, by ring⟩, ⟨x₂, 0, by ring⟩⟩
      · exact ⟨⟨0, x₁, by ring⟩, ⟨0, x₂, by ring⟩⟩
      · exact ⟨⟨d, -b, by rw [h₁, h₂]; ring⟩, ⟨-c, a, by rw [h₁, h₂]; ring⟩⟩
    have := hle hr
    simpa only [Ideal.colon_span, Submodule.mem_colon, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, smul_eq_mul, Ideal.mem_span_pair] using this

end RingTheory.Sequence.IsWeaklyRegular
