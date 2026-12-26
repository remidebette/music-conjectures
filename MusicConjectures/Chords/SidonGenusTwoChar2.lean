module

public import MusicConjectures.Chords.SidonGenusTwoChar2Gen

/-!
# Sidon sets in Jacobians of characteristic-2 genus-2 curves `y² + y = f(x)`

Thin specialisation of `SidonGenusTwoChar2Gen.lean` (`y² + h(x) y = f(x)`) to `h = 1`.
For `h = 1`, the smoothness condition `IsCoprime 1 (h'² f + f'²)` holds automatically with no
`Squarefree f` hypothesis, and `h ≠ 0`, `h.natDegree ≤ 2` are trivial.

Exposes the exact API consumed by `GreenSidon.lean` and `SidonReduction.lean`:
* `HypRing f` (`abbrev` for `SidonGenusTwoChar2Gen.HypRing 1 f`);
* `isDomain_of_deg`, `isDedekindDomain`;
* `exists_isBabaiSosSidon_classGroup`;
* `finite_and_natCard_classGroup_le` (`≤ 4 q²`);
* `card_filter_artinSchreier_X_pow_five_add_C` (`2 * |S| = |F|` when `gcd(5, |F| - 1) = 1`).

## Sources

* A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, Int. Math. Res. Not.
  (2024), [arXiv:2301.12878](https://arxiv.org/abs/2301.12878), Theorem 1 p. 1: the image
  of a curve of genus at least 2 in its Jacobian is a Sidon set, and a symmetric Sidon set when the
  curve is hyperelliptic.
-/

@[expose] public section

open Polynomial Finset

namespace SidonGenusTwoChar2

noncomputable section

variable {F : Type*} [Field F]

/-- Coordinate ring `F[X][Y] / (Y² + Y - f(X))` as the `h = 1` case of
`SidonGenusTwoChar2Gen.HypRing`. -/
abbrev HypRing (f : F[X]) := SidonGenusTwoChar2Gen.HypRing (1 : F[X]) f

namespace HypRing

variable {f : F[X]}

lemma isDomain_of_deg (h2 : (2 : F) = 0) (hf : f.natDegree = 5) : IsDomain (HypRing f) :=
  SidonGenusTwoChar2Gen.HypRing.isDomain_of_deg h2 (by simp) hf

theorem isDedekindDomain (h2 : (2 : F) = 0) (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_deg h2 hf
    IsDedekindDomain (HypRing f) :=
  SidonGenusTwoChar2Gen.HypRing.isDedekindDomain h2 one_ne_zero (by simp) hf isCoprime_one_left

theorem exists_isBabaiSosSidon_classGroup [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0)
    (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_deg h2 hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
    ∃ S : Finset (Additive (ClassGroup (HypRing f))),
      S.IsBabaiSosSidon ∧
      #S = (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)
            #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = f.eval x)) := by
  have : IsDomain (HypRing f) := isDomain_of_deg h2 hf
  have : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
  obtain ⟨S, hS, hcard⟩ :=
    SidonGenusTwoChar2Gen.HypRing.exists_isBabaiSosSidon_classGroup
      (h := (1 : F[X])) h2 one_ne_zero (by simp) hf isCoprime_one_left
  refine ⟨S, hS, ?_⟩
  rw [hcard]
  congr 1; ext x; simp

theorem finite_and_natCard_classGroup_le [Fintype F] [DecidableEq F]
    (h2 : (2 : F) = 0) (hf : f.natDegree = 5) :
    haveI : IsDomain (HypRing f) := isDomain_of_deg h2 hf
    haveI : IsDedekindDomain (HypRing f) := isDedekindDomain h2 hf
    Finite (ClassGroup (HypRing f)) ∧
      Nat.card (ClassGroup (HypRing f)) ≤ 4 * (Fintype.card F) ^ 2 :=
  SidonGenusTwoChar2Gen.HypRing.finite_and_natCard_classGroup_le
    (h := (1 : F[X])) h2 one_ne_zero (by simp) hf isCoprime_one_left

/-- For every finite field `F` of characteristic `2` with `gcd(5, |F| - 1) = 1` (i.e. `𝔽_{2^m}`
with `4 ∤ m`) and every `c ∈ F`, `x ↦ x⁵ + c` is bijective and `y ↦ y² + y` is `2`-to-`1` onto
its image, so exactly half of `F` lies in the image: `2 * |S| = |F|`. -/
theorem card_filter_artinSchreier_X_pow_five_add_C [Fintype F] [DecidableEq F]
    (h2 : (2 : F) = 0) (hcop : Nat.Coprime 5 (Fintype.card F - 1)) (c : F) :
    2 * (haveI := Classical.decPred (fun x : F => ∃ y : F, y ^ 2 + y = (X ^ 5 + C c).eval x)
         #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = (X ^ 5 + C c).eval x)) =
      Fintype.card F := by
  have hbij_pow : Function.Bijective (fun x : F => x ^ 5) := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => ?_
    by_cases hx : x = 0
    · subst hx
      have : y ^ 5 = 0 := by simpa using hxy.symm
      exact (eq_zero_of_pow_eq_zero this).symm
    · have hy : y ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide)] at hxy; exact hx (eq_zero_of_pow_eq_zero hxy)
      have hord : (x * y⁻¹) ^ 5 = 1 := by
        rw [mul_pow, inv_pow, hxy, mul_inv_cancel₀ (pow_ne_zero 5 hy)]
      have hcard_one : (x * y⁻¹) ^ (Fintype.card F - 1) = 1 :=
        FiniteField.pow_card_sub_one_eq_one _ (mul_ne_zero hx (inv_ne_zero hy))
      have h1 : (x * y⁻¹) ^ Nat.gcd 5 (Fintype.card F - 1) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one]
        exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hord) (orderOf_dvd_of_pow_eq_one hcard_one)
      rw [hcop.gcd_eq_one, pow_one] at h1
      exact (mul_inv_eq_one₀ hy).1 h1
  have hbij : Function.Bijective (fun x : F => (X ^ 5 + C c).eval x) := by
    have : (fun x : F => (X ^ 5 + C c).eval x) = (fun y => y + c) ∘ (fun x : F => x ^ 5) := by
      ext x; simp
    rw [this]
    exact (Equiv.addRight c).bijective.comp hbij_pow
  let e := Equiv.ofBijective _ hbij
  have hcard_eq : #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = (X ^ 5 + C c).eval x) =
      #(univ.filter fun z : F => ∃ y : F, y ^ 2 + y = z) := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro z hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have h := e.apply_symm_apply z
      change (X ^ 5 + C c).eval (e.symm z) = z at h
      rwa [h]
  suffices hmain : 2 * #(univ.filter fun x : F => ∃ y : F, y ^ 2 + y = (X ^ 5 + C c).eval x) =
      Fintype.card F by
    convert hmain using 2
    congr 1; ext x; simp
  rw [hcard_eq]
  have hfib : ∀ z : F, #(univ.filter fun y : F => y ^ 2 + y = z) =
      if (∃ y : F, y ^ 2 + y = z) then 2 else 0 := by
    intro z
    by_cases h : ∃ y : F, y ^ 2 + y = z
    · rw [ite_eq_left h]
      obtain ⟨r, hr⟩ := h
      have hne : r ≠ r + 1 := fun heq => one_ne_zero (by linear_combination -heq)
      have hset : (univ.filter fun y : F => y ^ 2 + y = z) = {r, r + 1} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hy
          have hfac : (y - r) * (y - (r + 1)) = 0 := by
            linear_combination hy - hr - (y * r + y - r ^ 2 - r) * h2
          rcases mul_eq_zero.1 hfac with h1 | h2'
          · exact Or.inl (sub_eq_zero.1 h1)
          · exact Or.inr (sub_eq_zero.1 h2')
        · rintro (rfl | rfl)
          · exact hr
          · linear_combination hr + (r + 1) * h2
      rw [hset, Finset.card_pair hne]
    · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy; exact h ⟨y, hy⟩
  have hsum : ∑ z : F, #(univ.filter fun y : F => y ^ 2 + y = z) = Fintype.card F := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  simp_rw [hfib] at hsum
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    mul_comm] at hsum
  exact hsum

end HypRing

end

end SidonGenusTwoChar2
