module

public import KnownResultsPaperLib.Combinatorics.Additive.SidonElementary
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Truncated unit power series groups `U_n(𝔽_q)` and Sidon sets from irreducible polynomials

For any finite field `F` of characteristic `p` and order `q = p ^ m`, let
$$
U_n(F) := \ker\bigl((F[X] / (X^{n+1}))^\times \xrightarrow{\mathrm{ev}_0} F^\times\bigr)
$$
be the finite abelian `p`-group of truncated power series `1 + a₁ X + ⋯ + a_n X^n mod X^{n+1}`
(order `q ^ n`).

We prove three completely elementary, self-contained theorems:

1. **Exact abelian group decomposition (`unitSeries_addEquiv_pi`):**
   $$
   \mathrm{Additive}(U_n(F)) \;\cong\;
     \prod_{\substack{1 \le i \le n \\ p \nmid i}}
       \bigl(\mathbb{Z} / p^{\lfloor \log_p(n / i) \rfloor + 1}\bigr)^m.
   $$
   Proof: pick an `𝔽_p`-basis `{b₁, ..., b_m}` of `F`. The generators `1 + b_j X^i` (`p ∤ i`) have
   orders dividing `p ^ (Nat.log p (n / i) + 1)` by Frobenius; downward induction on `d ∈ [1, n]`
   (using surjectivity of `a ↦ a^{p^r}` on `F`) proves the resulting homomorphism is surjective;
   and the unique factorisation `d = i · p^r` matches the cardinalities `p ^ (m * n)`.

2. **Exact Babai–Sós Sidon set in `Additive (U_{2k}(F))` (`exists_isBabaiSosSidon_unitSeries`):**
   Every monic irreducible polynomial `f ∈ F[X]` of degree `k ≥ 2` has `f(0) ≠ 0`, and its
   normalised reciprocal `recip f = f(0)⁻¹ · f.reverse` has degree `k`, constant term `1`, and is
   irreducible. If `(recip f₁)(recip f₂) ≡ (recip f₃)(recip f₄) (mod X^{2k+1})`, then equality
   holds in `F[X]` (since `deg ≤ 2k < 2k + 1`), forcing `{f₁, f₂} = {f₃, f₄}` by unique
   factorisation. Hence the set `S_k` of normalised reciprocals is a Babai–Sós Sidon set of size
   `N_q(k)` (the number of monic irreducible degree-`k` polynomials over `F`).

3. **Elementary lower bound on `N_q(k)` (`card_monic_irred_ge`):**
   Counting roots of `X^{q^k} - X` in its splitting field over `F` outside all proper subfields
   `𝔽_{q^d}` (`1 ≤ d ≤ k / 2`) yields
   $$
   q^k \le k \cdot N_q(k) + 2 q^{\lfloor k / 2 \rfloor}.
   $$
   In particular, for every `2 ≤ k ≤ 50`, every prime `p`, and every `m ≥ 1`,
   `0.01 · q ^ k ≤ N_q(k)`, giving unbounded-rank mixed-exponent Sidon families such as:
   * `p = 2, k = 2`: `(ℤ / 8)^m × (ℤ / 2)^m` (`|S| ≥ (4^m - 2^m) / 2`);
   * `p = 2, k = 3`: `(ℤ / 8)^m × (ℤ / 4)^m × (ℤ / 2)^m` (`|S| ≥ (8^m - 2^m) / 3`);
   * `p = 3, k = 2`: `(ℤ / 9)^m × (ℤ / 3)^{2m}` (`|S| ≥ (9^m - 3^m) / 2`);
   * `p = 3, k = 3`: `(ℤ / 9)^{2m} × (ℤ / 3)^{2m}`;
   * `p = 5, k = 3`: `(ℤ / 25)^m × (ℤ / 5)^{4m}` (unbounded rank, with `(ℤ / 25)^m`).

## Sources

* A. Forey, J. Fresán, E. Kowalski, *Sidon sets in algebraic geometry*, Int. Math. Res. Not.
  (2024), [arXiv:2301.12878](https://arxiv.org/abs/2301.12878), Lemma 5 p. 5 and pp. 5–6: the
  generalised Jacobians of the projective line with a modulus of degree 3 (units of
  `F[X] / (g)` modulo constants, for `g` of degree 3).
* H. Derksen, *Error correcting codes and `B_h`-sequences*, IEEE Trans. Inform. Theory 50 (2004),
  [arXiv:math/0311385](https://arxiv.org/abs/math/0311385), Theorem 5 p. 3: for a modulus `P` of
  degree `h`, the polynomials `X - a` with `P(a) ≠ 0` form a `B_h`-sequence in the units of
  `F_q[X] / (P)`.
* J. Cilleruelo, *Infinite Sidon sequences*,
  [arXiv:1209.0326](https://arxiv.org/abs/1209.0326), p. 3: irreducible polynomials of degree
  below `n / 2` over `F₂`, modulo an irreducible polynomial of degree `n`.
-/

@[expose] public section

open Polynomial Finset

namespace SidonUnitSeries

section Defs

variable (F : Type*) [Field F]

/-- Quotient ring `F[X] / (X ^ (n + 1))`. -/
abbrev TruncRing (n : ℕ) := F[X] ⧸ Ideal.span {(X : F[X]) ^ (n + 1)}

/-- Quotient map `F[X] →+* F[X] / (X ^ (n + 1))`. -/
noncomputable def mkTrunc (n : ℕ) : F[X] →+* TruncRing F n :=
  Ideal.Quotient.mk (Ideal.span {(X : F[X]) ^ (n + 1)})

/-- Evaluation at `0` descends to `F[X] / (X ^ (n + 1)) →+* F`. -/
noncomputable def evZero (n : ℕ) : TruncRing F n →+* F :=
  Ideal.Quotient.lift (Ideal.span {(X : F[X]) ^ (n + 1)}) (evalRingHom 0) fun f hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hf
    simp [map_mul, map_pow]

@[simp]
lemma evZero_mkTrunc (n : ℕ) (f : F[X]) : evZero F n (mkTrunc F n f) = f.coeff 0 := by
  simp [evZero, mkTrunc, ← coeff_zero_eq_eval_zero]

/-- The group `U_n(F) = { u ∈ (F[X] / (X ^ (n + 1)))ˣ | u(0) = 1 }`. -/
noncomputable def UnitSeries (n : ℕ) : Subgroup (TruncRing F n)ˣ :=
  (Units.map (evZero F n).toMonoidHom).ker

lemma mem_unitSeries_iff {n : ℕ} {u : (TruncRing F n)ˣ} :
    u ∈ UnitSeries F n ↔ evZero F n (u : TruncRing F n) = 1 := by
  simp [UnitSeries, MonoidHom.mem_ker, Units.ext_iff]

lemma mkTrunc_eq_iff {n : ℕ} {f g : F[X]} :
    mkTrunc F n f = mkTrunc F n g ↔ (X : F[X]) ^ (n + 1) ∣ f - g := by
  rw [mkTrunc, Ideal.Quotient.eq, Ideal.mem_span_singleton]

lemma isUnit_mkTrunc_of_coeff_zero_eq_one {n : ℕ} {f : F[X]} (hf : f.coeff 0 = 1) :
    IsUnit (mkTrunc F n f) := by
  set r : F[X] := 1 - f
  have hXr : (X : F[X]) ∣ r := by
    rw [X_dvd_iff]; simp [r, hf]
  have hnil : (mkTrunc F n r) ^ (n + 1) = 0 := by
    rw [← map_pow, mkTrunc, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd hXr (n + 1)
  have h1 : mkTrunc F n f = 1 - mkTrunc F n r := by
    simp [r, map_sub]
  rw [h1]
  have hgeom : (1 - mkTrunc F n r) * ∑ i ∈ range (n + 1), (mkTrunc F n r) ^ i =
      1 - (mkTrunc F n r) ^ (n + 1) := by
    have := geom_sum_mul_neg (mkTrunc F n r) (n + 1)
    linear_combination this
  rw [hnil, sub_zero] at hgeom
  exact isUnit_iff_exists_inv.2 ⟨_, hgeom⟩

/-- Build an element of `UnitSeries F n` from any polynomial `f` with `f.coeff 0 = 1`. -/
noncomputable def ofPoly {n : ℕ} (f : F[X]) (hf : f.coeff 0 = 1) : UnitSeries F n :=
  ⟨(isUnit_mkTrunc_of_coeff_zero_eq_one F hf).unit, by
    rw [mem_unitSeries_iff, IsUnit.unit_spec, evZero_mkTrunc, hf]⟩

@[simp]
lemma coe_ofPoly {n : ℕ} (f : F[X]) (hf : f.coeff 0 = 1) :
    (((ofPoly F (n := n) f hf).1 : (TruncRing F n)ˣ) : TruncRing F n) = mkTrunc F n f :=
  (isUnit_mkTrunc_of_coeff_zero_eq_one F hf).unit_spec

lemma ofPoly_mul {n : ℕ} {f g : F[X]} (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) :
    ofPoly F (n := n) f hf * ofPoly F (n := n) g hg =
      ofPoly F (n := n) (f * g) (by simp [mul_coeff_zero, hf, hg]) := by
  apply Subtype.ext; apply Units.ext
  change mkTrunc F n f * mkTrunc F n g = mkTrunc F n (f * g)
  rw [map_mul]

/-- The canonical polynomial representative of degree `≤ n` for an element of `TruncRing F n`. -/
noncomputable def reprPoly {n : ℕ} (x : TruncRing F n) : F[X] :=
  (Quotient.out x) %ₘ (X : F[X]) ^ (n + 1)

lemma mkTrunc_reprPoly {n : ℕ} (x : TruncRing F n) : mkTrunc F n (reprPoly F x) = x := by
  have hmod : (X : F[X]) ^ (n + 1) ∣ Quotient.out x - reprPoly F x := by
    refine ⟨Quotient.out x /ₘ (X : F[X]) ^ (n + 1), ?_⟩
    have hdiv := modByMonic_add_div (Quotient.out x) ((X : F[X]) ^ (n + 1))
    rw [reprPoly]; linear_combination -hdiv
  have heq : mkTrunc F n (reprPoly F x) = mkTrunc F n (Quotient.out x) :=
    (mkTrunc_eq_iff F).2 (by rw [show reprPoly F x - Quotient.out x = -(Quotient.out x - reprPoly F x) by ring]; exact dvd_neg.2 hmod)
  rw [heq]; exact Quotient.out_eq x

lemma reprPoly_natDegree_le {n : ℕ} (x : TruncRing F n) : (reprPoly F x).natDegree ≤ n := by
  have hlt : (reprPoly F x).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    have h := degree_modByMonic_lt (Quotient.out x) (monic_X_pow (n + 1) : ((X : F[X]) ^ (n + 1)).Monic)
    rwa [degree_X_pow] at h
  by_cases h0 : reprPoly F x = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0] at hlt
    exact Nat.lt_succ_iff.1 (WithBot.coe_lt_coe.1 hlt)

lemma reprPoly_coeff_zero {n : ℕ} (u : UnitSeries F n) :
    (reprPoly F (u.1 : TruncRing F n)).coeff 0 = 1 := by
  rw [← evZero_mkTrunc F n, mkTrunc_reprPoly, (mem_unitSeries_iff F).1 u.2]

lemma reprPoly_eq_of_mkTrunc_eq {n : ℕ} {x : TruncRing F n} {f : F[X]}
    (hdeg : f.natDegree ≤ n) (hmk : mkTrunc F n f = x) : reprPoly F x = f := by
  have hdvd : (X : F[X]) ^ (n + 1) ∣ reprPoly F x - f :=
    (mkTrunc_eq_iff F).1 (by rw [mkTrunc_reprPoly, hmk])
  by_contra hne
  have hsub_ne : reprPoly F x - f ≠ 0 := sub_ne_zero.2 hne
  have hle : n + 1 ≤ (reprPoly F x - f).natDegree := by
    have := natDegree_le_of_dvd hdvd hsub_ne
    rwa [natDegree_X_pow] at this
  have hup : (reprPoly F x - f).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le (reprPoly_natDegree_le F x) hdeg)
  omega

/-- Coefficient of a finite sum of polynomials. -/
private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (lcoeff F k) f s

/-- Bijection `UnitSeries F n ≃ (Fin n → F)` given by coefficients `1, ..., n`. -/
noncomputable def unitSeriesEquivFun (n : ℕ) : UnitSeries F n ≃ (Fin n → F) where
  toFun u i := (reprPoly F (u.1 : TruncRing F n)).coeff (i.val + 1)
  invFun c := ofPoly F (1 + ∑ i : Fin n, C (c i) * X ^ (i.val + 1)) (by
    rw [coeff_add, coeff_one, ite_eq_left rfl, coeff_finset_sum]
    simp)
  left_inv u := by
    apply Subtype.ext; apply Units.ext
    rw [coe_ofPoly]
    have hsum_eq : 1 + ∑ i : Fin n,
        C ((reprPoly F (u.1 : TruncRing F n)).coeff (i.val + 1)) * X ^ (i.val + 1) =
        reprPoly F (u.1 : TruncRing F n) := by
      ext k
      rw [coeff_add, coeff_one, coeff_finset_sum]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl, Finset.sum_eq_zero]
        · rw [add_zero]; exact (reprPoly_coeff_zero F u).symm
        · intro i _; simp
      · rw [ite_eq_right hk0, zero_add]
        by_cases hkn : k ≤ n
        · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
          · rw [coeff_C_mul_X_pow, ite_eq_left (show k = k - 1 + 1 by omega)]
            exact congrArg (reprPoly F (u.1 : TruncRing F n)).coeff (by dsimp only; omega)
          · intro i _ hi
            have hne : k ≠ i.val + 1 := fun h => hi (Fin.ext (show i.val = k - 1 by omega))
            rw [coeff_C_mul_X_pow, ite_eq_right hne]
          · intro h; exact absurd (mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reprPoly_natDegree_le F _) (by omega))).symm
          · intro i _
            have hne : k ≠ i.val + 1 := by omega
            rw [coeff_C_mul_X_pow, ite_eq_right hne]
    rw [hsum_eq, mkTrunc_reprPoly]
  right_inv c := by
    funext i
    dsimp only
    set g : F[X] := 1 + ∑ j : Fin n, C (c j) * X ^ (j.val + 1)
    have hdeg : g.natDegree ≤ n := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j _ => ?_⟩
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hg0 : g.coeff 0 = 1 := by
      rw [show g = 1 + ∑ j : Fin n, C (c j) * X ^ (j.val + 1) from rfl,
        coeff_add, coeff_one, ite_eq_left rfl, coeff_finset_sum]
      simp
    have hrepr : reprPoly F (((ofPoly F (n := n) g hg0).1 : (TruncRing F n)ˣ) : TruncRing F n) = g :=
      reprPoly_eq_of_mkTrunc_eq F hdeg (by rw [coe_ofPoly])
    rw [hrepr]
    rw [show g = 1 + ∑ j : Fin n, C (c j) * X ^ (j.val + 1) from rfl,
      coeff_add, coeff_one, ite_eq_right (Nat.add_one_ne_zero _), zero_add, coeff_finset_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hne : i.val + 1 ≠ j.val + 1 := fun h => hj (Fin.ext (by omega))
      rw [coeff_C_mul_X_pow, ite_eq_right hne]
    · intro h; exact absurd (mem_univ _) h

noncomputable instance [Fintype F] (n : ℕ) : Fintype (UnitSeries F n) :=
  Fintype.ofEquiv _ (unitSeriesEquivFun F n).symm

lemma card_unitSeries [Fintype F] (n : ℕ) :
    Fintype.card (UnitSeries F n) = (Fintype.card F) ^ n := by
  rw [Fintype.card_congr (unitSeriesEquivFun F n), Fintype.card_fun, Fintype.card_fin]

end Defs

/-! ## Exact abelian group structure of `UnitSeries F n` -/

section Structure

variable {F : Type*} [Field F]

/-- In characteristic `p`, `(1 + a X^i) ^ (p ^ r) = 1 + a ^ (p ^ r) X ^ (i * p ^ r)` in `F[X]`. -/
private lemma one_add_pow_prime_pow {p : ℕ} (hp : p.Prime) [CharP F p] (a : F) (i r : ℕ) :
    (1 + C a * (X : F[X]) ^ i) ^ (p ^ r) = 1 + C (a ^ (p ^ r)) * X ^ (i * p ^ r) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [add_pow_char_pow (1 : F[X]) (C a * X ^ i), one_pow, mul_pow, ← map_pow, ← pow_mul]

/-- The order of `1 + a X^i` in `UnitSeries F n` divides `p ^ (Nat.log p (n / i) + 1)`. -/
private lemma ofPoly_pow_eq_one {p : ℕ} (hp : p.Prime) [CharP F p] {n i : ℕ} (hi : 1 ≤ i)
    (a : F) :
    (ofPoly F (n := n) (1 + C a * X ^ i) (by simp [show 0 ≠ i by omega])) ^
      (p ^ (Nat.log p (n / i) + 1)) = 1 := by
  apply Subtype.ext; apply Units.ext
  change (mkTrunc F n (1 + C a * X ^ i)) ^ (p ^ (Nat.log p (n / i) + 1)) = 1
  rw [← map_pow, one_add_pow_prime_pow hp]
  have hgt : n / i < p ^ (Nat.log p (n / i) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (n / i)
  have hle : n + 1 ≤ i * p ^ (Nat.log p (n / i) + 1) := by
    have h1 : n < i * p ^ (Nat.log p (n / i) + 1) := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).1 hgt
      linarith
    omega
  symm
  rw [show (1 : TruncRing F n) = mkTrunc F n 1 from (map_one _).symm, mkTrunc_eq_iff]
  refine ⟨-(C (a ^ (p ^ (Nat.log p (n / i) + 1))) * X ^ (i * p ^ (Nat.log p (n / i) + 1) - (n + 1))), ?_⟩
  have hpow : (X : F[X]) ^ (n + 1) * X ^ (i * p ^ (Nat.log p (n / i) + 1) - (n + 1)) =
      X ^ (i * p ^ (Nat.log p (n / i) + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  calc 1 - (1 + C (a ^ (p ^ (Nat.log p (n / i) + 1))) * X ^ (i * p ^ (Nat.log p (n / i) + 1)))
      = -(C (a ^ (p ^ (Nat.log p (n / i) + 1))) * X ^ (i * p ^ (Nat.log p (n / i) + 1))) := by ring
    _ = X ^ (n + 1) * -(C (a ^ (p ^ (Nat.log p (n / i) + 1))) *
          X ^ (i * p ^ (Nat.log p (n / i) + 1) - (n + 1))) := by rw [← hpow]; ring

/-- Every `d ∈ [1, n]` factors uniquely as `d = i * p ^ r` with `i ∈ [1, n]`, `p ∤ i`, and
`0 ≤ r ≤ Nat.log p (n / i)`. -/
private lemma sum_log_eq_n {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ i ∈ (Icc 1 n).filter (fun i => ¬ p ∣ i), (Nat.log p (n / i) + 1) = n := by
  let S := (Icc 1 n).filter (fun i => ¬ p ∣ i)
  let T := (i : S) × Fin (Nat.log p (n / i.val) + 1)
  have hfactor : ∀ d : ℕ, 0 < d → ∃ i r : ℕ, ¬ p ∣ i ∧ d = i * p ^ r := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro hd
      by_cases hpd : p ∣ d
      · obtain ⟨d', hd'⟩ := hpd
        have hd'_pos : 0 < d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd'; omega
        have hd'_lt : d' < d := by rw [hd']; exact lt_mul_of_one_lt_left hd'_pos hp.one_lt
        obtain ⟨i, r, hnd, heq⟩ := ih d' hd'_lt hd'_pos
        exact ⟨i, r + 1, hnd, by rw [hd', heq, pow_succ]; ring⟩
      · exact ⟨d, 0, hpd, by simp⟩
  have huniq : ∀ {i₁ r₁ i₂ r₂ : ℕ}, ¬ p ∣ i₁ → ¬ p ∣ i₂ →
      i₁ * p ^ r₁ = i₂ * p ^ r₂ → i₁ = i₂ ∧ r₁ = r₂ := by
    intro i₁ r₁ i₂ r₂ h1 h2 heq
    have hr : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd : p ∣ i₁ := by
          have : i₁ = i₂ * p ^ (r₂ - r₁) :=
            Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r₁) (by
              rw [heq, mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le])
          rw [this]
          exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) i₂
        exact h1 hd
      · have hd : p ∣ i₂ := by
          have : i₂ = i₁ * p ^ (r₁ - r₂) :=
            Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r₂) (by
              rw [← heq, mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le])
          rw [this]
          exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) i₁
        exact h2 hd
    subst hr
    exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r₁) heq, rfl⟩
  let e : T ≃ Icc 1 n :=
    { toFun := fun ⟨i, r⟩ => ⟨i.val * p ^ r.val, by
        have hi := (mem_filter.1 i.2).1
        have hi1 : 1 ≤ i.val := (mem_Icc.1 hi).1
        have hpos : 0 < i.val * p ^ r.val := mul_pos (by omega) (pow_pos hp.pos _)
        have hle : i.val * p ^ r.val ≤ n := by
          have hr_le : r.val ≤ Nat.log p (n / i.val) := Nat.lt_succ_iff.1 r.isLt
          have hp_le : p ^ r.val ≤ n / i.val :=
            (Nat.pow_le_pow_right hp.pos hr_le).trans (Nat.pow_log_le_self p (by
              have := (mem_Icc.1 hi).2
              exact Nat.ne_of_gt (Nat.div_pos this (by omega))))
          have := Nat.mul_le_mul_left i.val hp_le
          exact this.trans (Nat.mul_div_le n i.val)
        exact mem_Icc.2 ⟨hpos, hle⟩⟩
      invFun := fun d =>
        let hd := mem_Icc.1 d.2
        let h := hfactor d.val hd.1
        let i := h.choose
        let r := h.choose_spec.choose
        have hspec := h.choose_spec.choose_spec
        have hi_mem : i ∈ S := mem_filter.2 ⟨mem_Icc.2 ⟨
          Nat.pos_of_ne_zero fun h0 => by
            have := hspec.2; change ↑d = i * p ^ r at this; rw [h0, zero_mul] at this; omega,
          (Nat.le_mul_of_pos_right i (pow_pos hp.pos r)).trans (hspec.2 ▸ hd.2)⟩, hspec.1⟩
        have hr_lt : r < Nat.log p (n / i) + 1 := by
          refine Nat.lt_succ_iff.2 (Nat.le_log_of_pow_le hp.one_lt ?_)
          exact (Nat.le_div_iff_mul_le (by have := (mem_Icc.1 (mem_filter.1 hi_mem).1).1; omega)).2
            (by rw [mul_comm]; exact hspec.2.symm ▸ hd.2)
        ⟨⟨i, hi_mem⟩, ⟨r, hr_lt⟩⟩
      left_inv := fun ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ => by
        dsimp only
        have hnd : ¬ p ∣ i := (mem_filter.1 hi).2
        let h := hfactor (i * p ^ r) (mul_pos (by have := (mem_Icc.1 (mem_filter.1 hi).1).1; omega) (pow_pos hp.pos r))
        have hspec := h.choose_spec.choose_spec
        obtain ⟨hi_eq, hr_eq⟩ := huniq hspec.1 hnd hspec.2.symm
        apply Sigma.ext
        · exact Subtype.ext hi_eq
        · exact (Fin.heq_ext_iff (congrArg (fun x => Nat.log p (n / x) + 1) hi_eq)).2 hr_eq
      right_inv := fun ⟨d, hd⟩ => by
        apply Subtype.ext
        dsimp only
        exact (hfactor d (mem_Icc.1 hd).1).choose_spec.choose_spec.2.symm }
  have hcard : Fintype.card T = Fintype.card (Icc 1 n) := Fintype.card_congr e
  rw [Fintype.card_sigma, Fintype.card_coe, Nat.card_Icc] at hcard
  have hsum : ∑ i : S, Fintype.card (Fin (Nat.log p (n / i.val) + 1)) =
      ∑ i ∈ S, (Nat.log p (n / i) + 1) := by
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort S (fun i => Nat.log p (n / i) + 1)
  rw [hsum] at hcard
  simpa using hcard

/-- **Exact abelian group decomposition of `UnitSeries F n`:** over any finite field `F` of
characteristic `p` and order `p ^ m`,
$$
\mathrm{Additive}(U_n(F)) \;\cong\;
  \prod_{\substack{1 \le i \le n \\ p \nmid i}}
    \bigl(\mathbb{Z} / p^{\lfloor \log_p(n / i) \rfloor + 1}\bigr)^m.
$$ -/
theorem unitSeries_addEquiv_pi [Fintype F] {p m : ℕ} (hp : p.Prime) [CharP F p]
    (hFcard : Fintype.card F = p ^ m) (n : ℕ) :
    Nonempty (Additive (UnitSeries F n) ≃+
      ((i : (Icc 1 n).filter (fun i => ¬ p ∣ i)) →
        Fin m → ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1)))) := by
  have : Fact p.Prime := ⟨hp⟩
  -- `F` as a `ZMod p`-vector space has cardinality `p ^ m`, hence `finrank = m`.
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have hfinrank : Module.finrank (ZMod p) F = m := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card, hFcard] at hcard
    exact (Nat.pow_right_injective hp.two_le hcard).symm
  let B : Module.Basis (Fin m) (ZMod p) F := Module.finBasisOfFinrankEq (ZMod p) F hfinrank
  let S := (Icc 1 n).filter (fun i => ¬ p ∣ i)
  let G := (i : S) → Fin m → ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1))
  -- Generator homomorphism for a single `(i, j)`.
  let gen (i : S) (j : Fin m) : UnitSeries F n :=
    ofPoly F (1 + C (B j) * X ^ (i : ℕ)) (by
      have hi1 : 1 ≤ (i : ℕ) := (mem_Icc.1 (mem_filter.1 i.2).1).1
      simp [show 0 ≠ (i : ℕ) by omega])
  let genZHom (i : S) (j : Fin m) : ℤ →+ Additive (UnitSeries F n) :=
    { toFun := fun k => k • Additive.ofMul (gen i j)
      map_zero' := zero_zsmul _
      map_add' := fun k l => add_zsmul _ k l }
  let genHom (i : S) (j : Fin m) :
      ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1)) →+ Additive (UnitSeries F n) :=
    ZMod.lift (p ^ (Nat.log p (n / (i : ℕ)) + 1))
      ⟨genZHom i j, by
        change (((p ^ (Nat.log p (n / (i : ℕ)) + 1) : ℕ) : ℤ) • Additive.ofMul (gen i j)) = 0
        rw [natCast_zsmul]
        show Additive.ofMul ((gen i j) ^ (p ^ (Nat.log p (n / (i : ℕ)) + 1))) = Additive.ofMul 1
        congr 1
        exact ofPoly_pow_eq_one hp (mem_Icc.1 (mem_filter.1 i.2).1).1 (B j)⟩
  let φ : G →+ Additive (UnitSeries F n) :=
    { toFun := fun c => ∑ i : S, ∑ j : Fin m, genHom i j (c i j)
      map_zero' := by simp [show ∀ (i : S) (j : Fin m), ((0 : G) i j) = 0 from fun _ _ => rfl]
      map_add' := fun c₁ c₂ => by
        simp only [show ∀ (i : S) (j : Fin m), ((c₁ + c₂) i j) = c₁ i j + c₂ i j from
          fun _ _ => rfl, map_add, Finset.sum_add_distrib] }
  -- Key congruence: `(1 + b X^d) ≡ ∏_j (1 + B_j X^i)^(k_j * p^r) (mod X^(d+1))`.
  have hmod_step : ∀ (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) (c : F),
      ∃ g : G, mkTrunc F n (1 + C c * X ^ d) -
          (((Additive.toMul (φ g)).1 : (TruncRing F n)ˣ) : TruncRing F n) ∈
        Ideal.span {mkTrunc F n (X ^ (d + 1))} := by
    intro d hd hdn c
    -- Factor `d = i * p ^ r` with `p ∤ i`.
    have hfac : ∀ t : ℕ, 0 < t → ∃ i r : ℕ, ¬ p ∣ i ∧ t = i * p ^ r := by
      intro t
      induction t using Nat.strongRecOn with
      | _ t ih =>
        intro ht
        by_cases hpt : p ∣ t
        · obtain ⟨t', ht'⟩ := hpt
          have ht'_pos : 0 < t' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ht'; omega
          have ht'_lt : t' < t := by rw [ht']; exact lt_mul_of_one_lt_left ht'_pos hp.one_lt
          obtain ⟨i, r, hnd, heq⟩ := ih t' ht'_lt ht'_pos
          exact ⟨i, r + 1, hnd, by rw [ht', heq, pow_succ]; ring⟩
        · exact ⟨t, 0, hpt, by simp⟩
    obtain ⟨i, r, hnd, hdeq⟩ := hfac d hd
    have hi1 : 1 ≤ i := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hdeq; omega
    have hin : i ≤ n := (Nat.le_mul_of_pos_right i (pow_pos hp.pos r)).trans (hdeq ▸ hdn)
    have hi_mem : i ∈ S := mem_filter.2 ⟨mem_Icc.2 ⟨hi1, hin⟩, hnd⟩
    have hr_le : r ≤ Nat.log p (n / i) :=
      Nat.le_log_of_pow_le hp.one_lt ((Nat.le_div_iff_mul_le (by omega : 0 < i)).2
        (by rw [mul_comm, ← hdeq]; exact hdn))
    -- Surjectivity of Frobenius `a ↦ a ^ (p ^ r)` on the finite field `F`.
    have hfrob_surj : Function.Surjective (fun a : F => a ^ (p ^ r)) := by
      refine Finite.injective_iff_surjective.1 fun a b hab => ?_
      have hsub : (a - b) ^ (p ^ r) = 0 := by rw [sub_pow_char_pow, hab, sub_self]
      exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hsub)
    obtain ⟨a, ha⟩ := hfrob_surj c
    -- Expand `a = ∑ j, (B.repr a j) • B j` over `ZMod p`.
    let coeff (j : Fin m) : ℕ := (B.repr a j).val
    let g : G := fun i' j =>
      if h : i' = ⟨i, hi_mem⟩ then
        ((coeff j * p ^ r : ℕ) : ZMod (p ^ (Nat.log p (n / (i' : ℕ)) + 1)))
      else 0
    refine ⟨g, ?_⟩
    -- Evaluate `φ g` explicitly as `∏_j (1 + B_j^{p^r} X^d)^(coeff j)`.
    have hφg : (((Additive.toMul (φ g)).1 : (TruncRing F n)ˣ) : TruncRing F n) =
        mkTrunc F n (∏ j : Fin m, (1 + C ((B j) ^ (p ^ r)) * X ^ d) ^ coeff j) := by
      have hcast_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Additive (UnitSeries F n)),
          (((Additive.toMul (∑ i ∈ s, f i)).1 : (TruncRing F n)ˣ) : TruncRing F n) =
          ∏ i ∈ s, (((Additive.toMul (f i)).1 : (TruncRing F n)ˣ) : TruncRing F n) := by
        intro ι s f
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.prod_cons, ← ih]
          rfl
      rw [show φ g = ∑ i' : S, ∑ j : Fin m, genHom i' j (g i' j) from rfl, hcast_sum]
      rw [Finset.prod_eq_single ⟨i, hi_mem⟩]
      · rw [hcast_sum, map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hgen_eval : (((Additive.toMul (genHom ⟨i, hi_mem⟩ j (g ⟨i, hi_mem⟩ j))).1 :
            (TruncRing F n)ˣ) : TruncRing F n) =
            (mkTrunc F n (1 + C (B j) * X ^ i)) ^ (coeff j * p ^ r) := by
          have hg_eq : g ⟨i, hi_mem⟩ j =
              ((coeff j * p ^ r : ℕ) : ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1))) :=
            dite_eq_left rfl
          have hlift : genHom ⟨i, hi_mem⟩ j
              ((coeff j * p ^ r : ℕ) : ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1))) =
              (coeff j * p ^ r : ℕ) • Additive.ofMul (gen ⟨i, hi_mem⟩ j) := by
            have h1 : ((coeff j * p ^ r : ℕ) : ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1))) =
                (coeff j * p ^ r : ℕ) • (1 : ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1))) := by
              rw [nsmul_one]
            rw [h1, map_nsmul]
            have h2 : genHom ⟨i, hi_mem⟩ j 1 = Additive.ofMul (gen ⟨i, hi_mem⟩ j) := by
              rw [show (1 : ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1))) =
                ((1 : ℤ) : ZMod (p ^ (Nat.log p (n / (i : ℕ)) + 1))) by simp]
              change ZMod.lift (p ^ (Nat.log p (n / (i : ℕ)) + 1)) ⟨genZHom ⟨i, hi_mem⟩ j, _⟩ (1 : ℤ) = _
              rw [ZMod.lift_coe]
              simp [genZHom]
            rw [h2]
          rw [hg_eq, hlift]
          rw [show (coeff j * p ^ r : ℕ) • Additive.ofMul (gen ⟨i, hi_mem⟩ j) =
            Additive.ofMul ((gen ⟨i, hi_mem⟩ j) ^ (coeff j * p ^ r)) from rfl]
          simp [gen, coe_ofPoly]
        rw [hgen_eval, ← map_pow, mul_comm (coeff j) (p ^ r), pow_mul,
          one_add_pow_prime_pow hp, ← hdeq]
      · intro i' _ hi'
        rw [hcast_sum]
        refine Finset.prod_eq_one fun j _ => ?_
        simp [g, hi']
      · intro h; exact absurd (mem_univ _) h
    rw [hφg, ← map_sub]
    -- Show `X^(d+1) ∣ ∏_j (1 + C (c_j) X^d)^{k_j} - (1 + C (∑ k_j c_j) X^d)`.
    have hprod_cong : ∀ (s : Finset (Fin m)) (w : Fin m → F) (k : Fin m → ℕ),
        (X : F[X]) ^ (d + 1) ∣
          (∏ j ∈ s, (1 + C (w j) * X ^ d) ^ k j) - (1 + C (∑ j ∈ s, (k j : F) * w j) * X ^ d) := by
      intro s w k
      have hsingle : ∀ (v : F) (t : ℕ),
          (X : F[X]) ^ (d + 1) ∣ (1 + C v * X ^ d) ^ t - (1 + C ((t : F) * v) * X ^ d) := by
        intro v t
        induction t with
        | zero => simp
        | succ t ih =>
          have h2d : (X : F[X]) ^ (d + 1) ∣ X ^ d * X ^ d := by
            rw [← pow_add]; exact pow_dvd_pow X (by omega)
          have hstep : (1 + C v * X ^ d) ^ (t + 1) - (1 + C (((t + 1 : ℕ) : F) * v) * X ^ d) =
              ((1 + C v * X ^ d) ^ t - (1 + C ((t : F) * v) * X ^ d)) * (1 + C v * X ^ d) +
                C ((t : F) * v * v) * (X ^ d * X ^ d) := by
            rw [pow_succ, Nat.cast_succ, add_mul, one_mul, map_add, map_mul]
            simp only [map_mul]
            ring
          rw [hstep]
          exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h2d _)
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have h2d : (X : F[X]) ^ (d + 1) ∣ X ^ d * X ^ d := by
          rw [← pow_add]; exact pow_dvd_pow X (by omega)
        set P := (1 + C (w j) * X ^ d) ^ k j
        set Q := ∏ l ∈ s, (1 + C (w l) * X ^ d) ^ k l
        set p₁ := 1 + C ((k j : F) * w j) * X ^ d
        set q₁ := 1 + C (∑ l ∈ s, (k l : F) * w l) * X ^ d
        have hstep : P * Q - (1 + C ((k j : F) * w j + ∑ l ∈ s, (k l : F) * w l) * X ^ d) =
            (P - p₁) * Q + p₁ * (Q - q₁) +
              C ((k j : F) * w j * ∑ l ∈ s, (k l : F) * w l) * (X ^ d * X ^ d) := by
          simp only [p₁, q₁, map_add, map_mul]; ring
        rw [hstep]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left (hsingle (w j) (k j)) Q)
          (dvd_mul_of_dvd_right ih p₁)) (dvd_mul_of_dvd_right h2d _)
    have hsum_eq : ∑ j : Fin m, (coeff j : F) * (B j) ^ (p ^ r) = c := by
      have hBexp : ∑ j : Fin m, (coeff j : F) * B j = a := by
        have h := B.sum_repr a
        rw [← h]
        refine Finset.sum_congr rfl fun j _ => ?_
        change ((B.repr a j).val : F) * B j = (B.repr a j) • B j
        have hval : ((B.repr a j).val : ZMod p) = B.repr a j := ZMod.natCast_zmod_val _
        calc ((B.repr a j).val : F) * B j = ((B.repr a j).val : ℕ) • B j := (nsmul_eq_mul _ _).symm
          _ = ((B.repr a j).val : ZMod p) • B j := (Nat.cast_smul_eq_nsmul (ZMod p) _ _).symm
          _ = (B.repr a j) • B j := by rw [hval]
      change ∑ j : Fin m, (coeff j : F) * (B j) ^ (p ^ r) = c
      rw [← show a ^ (p ^ r) = c from ha, ← hBexp, sum_pow_char_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← map_natCast (algebraMap (ZMod p) F)]
      have hnat_pow : ((coeff j : ZMod p)) ^ (p ^ r) = (coeff j : ZMod p) := by
        have hstep : ∀ t : ℕ, ((coeff j : ZMod p)) ^ (p ^ t) = (coeff j : ZMod p) := fun t => by
          induction t with
          | zero => simp
          | succ t ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        exact hstep r
      have hmap : ((coeff j : ℕ) : F) ^ (p ^ r) = ((coeff j : ℕ) : F) := by
        rw [← map_natCast (algebraMap (ZMod p) F), ← map_pow, hnat_pow, map_natCast]
      rw [map_natCast, hmap]
    have hdvd := hprod_cong Finset.univ (fun j => (B j) ^ (p ^ r)) coeff
    rw [hsum_eq] at hdvd
    rw [Ideal.mem_span_singleton]
    have hneg := dvd_neg.2 hdvd
    rw [neg_sub] at hneg
    obtain ⟨q, hq⟩ := hneg
    exact ⟨mkTrunc F n q, by rw [← map_mul, hq]⟩
  -- Surjectivity of `φ` by downward induction on the order of vanishing `d`.
  have hsurj : Function.Surjective φ := by
    intro u
    have hind : ∀ k : ℕ, k ≤ n + 1 → ∀ v : UnitSeries F n,
        (X : F[X]) ^ (n + 1 - k) ∣ reprPoly F (v.1 : TruncRing F n) - 1 →
        ∃ g : G, φ g = Additive.ofMul v := by
      intro k
      induction k with
      | zero =>
        intro _ v hv
        refine ⟨0, ?_⟩
        rw [map_zero]
        symm
        change v = 1
        apply Subtype.ext; apply Units.ext
        rw [← mkTrunc_reprPoly F (v.1 : TruncRing F n)]
        change mkTrunc F n (reprPoly F (v.1 : TruncRing F n)) = mkTrunc F n 1
        exact (mkTrunc_eq_iff F).2 (by simpa using hv)
      | succ k ih =>
        intro hk v hv
        set d : ℕ := n + 1 - (k + 1)
        have hd_lt : d ≤ n := by omega
        by_cases hd0 : d = 0
        · -- `k = n`, just handle `d = 0` directly via `reprPoly_coeff_zero = 1`
          have hv1 : (X : F[X]) ^ 1 ∣ reprPoly F (v.1 : TruncRing F n) - 1 := by
            rw [pow_one, X_dvd_iff]; simp [reprPoly_coeff_zero F v]
          have : n + 1 - k = 1 := by omega
          exact ih (by omega) v (by rwa [this])
        · have hd1 : 1 ≤ d := by omega
          set c : F := (reprPoly F (v.1 : TruncRing F n)).coeff d
          obtain ⟨g, hg⟩ := hmod_step d hd1 hd_lt c
          let w : UnitSeries F n := (Additive.toMul (φ g))⁻¹ * v
          have hw_div : (X : F[X]) ^ (d + 1) ∣ reprPoly F (w.1 : TruncRing F n) - 1 := by
            have h1 : (mkTrunc F n (1 + C c * X ^ d)) -
                (((Additive.toMul (φ g)).1 : (TruncRing F n)ˣ) : TruncRing F n) ∈
                Ideal.span {mkTrunc F n (X ^ (d + 1))} := hg
            have h2 : mkTrunc F n (reprPoly F (v.1 : TruncRing F n)) - mkTrunc F n (1 + C c * X ^ d) ∈
                Ideal.span {mkTrunc F n (X ^ (d + 1))} := by
              rw [← map_sub, Ideal.mem_span_singleton]
              have hdvd' : (X : F[X]) ^ (d + 1) ∣ reprPoly F (v.1 : TruncRing F n) - (1 + C c * X ^ d) := by
                rw [X_pow_dvd_iff]
                intro j hj
                rw [coeff_sub, coeff_add, coeff_one, coeff_C_mul_X_pow]
                by_cases hjd : j = d
                · subst hjd; simp [c, hd0]
                · simp only [hjd, ite_false, add_zero]
                  by_cases hj0 : j = 0
                  · subst hj0; simp [reprPoly_coeff_zero F v]
                  · simp only [hj0, ite_false, sub_zero]
                    have hlt : j < n + 1 - (k + 1) := by omega
                    have := (X_pow_dvd_iff.1 hv) j hlt
                    simpa [coeff_sub, coeff_one, hj0] using this
              obtain ⟨q, hq⟩ := hdvd'
              exact ⟨mkTrunc F n q, by rw [← map_mul, hq]⟩
            have hsum : (v.1 : TruncRing F n) -
                (((Additive.toMul (φ g)).1 : (TruncRing F n)ˣ) : TruncRing F n) ∈
                Ideal.span {mkTrunc F n (X ^ (d + 1))} := by
              rw [← mkTrunc_reprPoly F (v.1 : TruncRing F n)]
              have := Ideal.add_mem _ h2 h1
              convert this using 1; ring
            have hmul : (w.1 : TruncRing F n) - 1 ∈ Ideal.span {mkTrunc F n (X ^ (d + 1))} := by
              have hinv := Ideal.mul_mem_left _
                ((((Additive.toMul (φ g))⁻¹).1 : (TruncRing F n)ˣ) : TruncRing F n) hsum
              have heq : ((((Additive.toMul (φ g))⁻¹).1 : (TruncRing F n)ˣ) : TruncRing F n) *
                  ((v.1 : TruncRing F n) - (((Additive.toMul (φ g)).1 : (TruncRing F n)ˣ) : TruncRing F n)) =
                  (w.1 : TruncRing F n) - 1 := by
                rw [mul_sub, show ((((Additive.toMul (φ g))⁻¹).1 : (TruncRing F n)ˣ) : TruncRing F n) *
                    (((Additive.toMul (φ g)).1 : (TruncRing F n)ˣ) : TruncRing F n) = 1 from
                    Units.inv_mul _]
                rfl
              rwa [heq] at hinv
            obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hmul
            have hrepr : mkTrunc F n (reprPoly F (w.1 : TruncRing F n) - 1) =
                mkTrunc F n (X ^ (d + 1) * reprPoly F t) := by
              rw [map_sub, mkTrunc_reprPoly, map_one, map_mul, mkTrunc_reprPoly, ht]
            obtain ⟨q, hq⟩ := (mkTrunc_eq_iff F).1 hrepr
            have hdvd_n : (X : F[X]) ^ (d + 1) ∣ (X : F[X]) ^ (n + 1) :=
              pow_dvd_pow X (by omega)
            have : reprPoly F (w.1 : TruncRing F n) - 1 = X ^ (d + 1) * reprPoly F t + X ^ (n + 1) * q := by
              linear_combination hq
            rw [this]
            exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd_n _)
          have hidx : n + 1 - k = d + 1 := by omega
          obtain ⟨g', hg'⟩ := ih (by omega) w (by rwa [hidx])
          refine ⟨g + g', ?_⟩
          rw [map_add, hg']
          change Additive.ofMul (Additive.toMul (φ g) * w) = Additive.ofMul v
          simp [w]
    obtain ⟨g, hg⟩ := hind (n + 1) le_rfl (Additive.toMul u) (by simp)
    exact ⟨g, hg⟩
  -- Matching cardinalities turn surjectivity into an `AddEquiv`.
  have hcard_dom : Fintype.card G = p ^ (m * n) := by
    simp only [G, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod : ∏ i : S, (p ^ (Nat.log p (n / (i : ℕ)) + 1)) ^ m =
        ∏ i ∈ S, p ^ (m * (Nat.log p (n / i) + 1)) := by
      have h1 : ∀ i : S, (p ^ (Nat.log p (n / (i : ℕ)) + 1)) ^ m =
          p ^ (m * (Nat.log p (n / (i : ℕ)) + 1)) := fun i => by rw [← pow_mul, mul_comm]
      simp_rw [h1]
      exact Finset.prod_coe_sort S (fun i => p ^ (m * (Nat.log p (n / i) + 1)))
    rw [hprod, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_log_eq_n hp n]
  have hcard_cod : Fintype.card (Additive (UnitSeries F n)) = p ^ (m * n) := by
    rw [Fintype.card_congr Additive.toMul, card_unitSeries, hFcard, ← pow_mul]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).2 ⟨hsurj, by rw [hcard_dom, hcard_cod]⟩
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

end Structure

/-! ## Elementary lower bound on the number of monic irreducible degree-`k` polynomials -/

section IrredCount

variable (F : Type*) [Field F] [Fintype F]

/-- The finite set of monic irreducible polynomials of degree `k` over a finite field `F`. -/
noncomputable def monicIrredFinset (k : ℕ) : Finset F[X] := by
  classical
  exact ((univ : Finset (Fin k → F)).image fun c =>
    X ^ k + ∑ i : Fin k, C (c i) * X ^ i.val).filter Irreducible

lemma mem_monicIrredFinset_iff {k : ℕ} {f : F[X]} :
    f ∈ monicIrredFinset F k ↔ f.Monic ∧ f.natDegree = k ∧ Irreducible f := by
  classical
  simp only [monicIrredFinset, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨c, rfl⟩, hirr⟩
    have hlt : (∑ i : Fin k, C (c i) * X ^ i.val).natDegree < k := by
      by_cases hk0 : k = 0
      · subst hk0; simp at hirr
      · refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨by omega, fun i _ => lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) i.isLt⟩
    have hdeg_sum : (∑ i : Fin k, C (c i) * X ^ i.val).degree < (k : WithBot ℕ) := by
      by_cases h0 : (∑ i : Fin k, C (c i) * X ^ i.val) = 0
      · rw [h0, degree_zero]
        by_cases hk0 : k = 0
        · subst hk0; simp at hirr
        · exact WithBot.bot_lt_coe k
      · rw [degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.2 hlt
    have hndeg : (X ^ k + ∑ i : Fin k, C (c i) * X ^ i.val).natDegree = k := by
      by_cases hk0 : k = 0
      · subst hk0; simp at hirr
      · rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
    exact ⟨monic_X_pow_add hdeg_sum, hndeg, hirr⟩
  · rintro ⟨hmon, hdeg, hirr⟩
    refine ⟨⟨fun i => f.coeff i.val, ?_⟩, hirr⟩
    ext j
    rw [coeff_add, coeff_X_pow, coeff_finset_sum]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, Finset.sum_eq_zero]
      · rw [add_zero, ← hdeg]; exact hmon.leadingCoeff.symm
      · intro i _; rw [coeff_C_mul_X_pow, ite_eq_right (ne_of_gt i.isLt)]
    · rw [ite_eq_right hjk, zero_add]
      by_cases hlt : j < k
      · rw [Finset.sum_eq_single ⟨j, hlt⟩]
        · simp
        · intro i _ hi
          rw [coeff_C_mul_X_pow, ite_eq_right (show j ≠ i.val from fun h => hi (Fin.ext h.symm))]
        · intro h; exact absurd (mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro i _; rw [coeff_C_mul_X_pow, ite_eq_right (show j ≠ i.val by omega)]

/-- Elementary lower bound on the number of monic irreducible polynomials of degree `k ≥ 1` over
a finite field `F` of cardinality `q`:
$$
q ^ k \le k \cdot \#(\mathrm{monicIrredFinset}\;F\;k) + \sum_{d = 1}^{\lfloor k / 2 \rfloor} q ^ d.
$$ -/
lemma card_monicIrred_bound {k : ℕ} (hk : 1 ≤ k) :
    (Fintype.card F) ^ k ≤
      k * #(monicIrredFinset F k) + ∑ d ∈ Icc 1 (k / 2), (Fintype.card F) ^ d := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set P : F[X] := X ^ (q ^ k) - X
  let E := P.SplittingField
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  -- `P` is separable (derivative is `-1`).
  have hP_sep : P.Separable := by
    have hderiv : derivative P = -1 := by
      simp only [P, derivative_sub, derivative_X_pow, derivative_X]
      have hqk0 : ((q ^ k : ℕ) : F) = 0 := by
        rw [show q ^ k = q * q ^ (k - 1) by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'], Nat.cast_mul,
          Nat.cast_card_eq_zero, zero_mul]
      rw [hqk0, map_zero, zero_mul, zero_sub]
    refine IsCoprime.symm ⟨-1, 0, by rw [hderiv]; ring⟩
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 : P.natDegree = q ^ k := by
      rw [show P = X ^ (q ^ k) - X from rfl, natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow _
      · rw [natDegree_X, natDegree_X_pow]
        exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q)
    rw [h0, natDegree_zero] at h1
    have := pow_pos (by omega : 0 < q) k; omega
  have hP_deg : P.natDegree = q ^ k := by
    rw [show P = X ^ (q ^ k) - X from rfl, natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow _
    · rw [natDegree_X, natDegree_X_pow]
      exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q)
  have hsplits : (P.map (algebraMap F E)).Splits := SplittingField.splits P
  have hnodup : (P.map (algebraMap F E)).roots.Nodup :=
    nodup_roots (hP_sep.map)
  let R : Finset E := (P.map (algebraMap F E)).roots.toFinset
  have hR_card : #R = q ^ k := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hsplits.natDegree_eq_card_roots.symm,
      natDegree_map, hP_deg]
  -- Bad roots: those annihilated by `X ^ (q ^ d) - X` for some `1 ≤ d ≤ k / 2`.
  let badD (d : ℕ) : Finset E := ((X ^ (q ^ d) - X : F[X]).map (algebraMap F E)).roots.toFinset
  have hbadD_card : ∀ d ∈ Icc 1 (k / 2), #(badD d) ≤ q ^ d := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
    calc #(badD d) ≤ ((X ^ (q ^ d) - X : F[X]).map (algebraMap F E)).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ ((X ^ (q ^ d) - X : F[X]).map (algebraMap F E)).natDegree := card_roots' _
      _ = (X ^ (q ^ d) - X : F[X]).natDegree := natDegree_map _
      _ ≤ q ^ d := (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X_pow]) (by
          rw [natDegree_X]; exact le_trans (by omega) (Nat.le_self_pow (by omega) q)))
  let bad : Finset E := (Icc 1 (k / 2)).biUnion badD
  have hbad_card : #bad ≤ ∑ d ∈ Icc 1 (k / 2), q ^ d :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum hbadD_card)
  -- Good roots: those in `R \ bad` have minimal polynomial in `monicIrredFinset F k`.
  let good : Finset E := R \ bad
  have hgood_minpoly : ∀ α ∈ good, minpoly F α ∈ monicIrredFinset F k := by
    intro α hα
    have hαR : α ∈ R := (mem_sdiff.1 hα).1
    have hαbad : α ∉ bad := (mem_sdiff.1 hα).2
    have hα_root : α ^ (q ^ k) = α := by
      have hr := (mem_roots (map_ne_zero hP_ne)).1 (Multiset.mem_toFinset.1 hαR)
      simp only [IsRoot.def, P, Polynomial.map_sub, Polynomial.map_pow, map_X,
        eval_sub, eval_pow, eval_X, sub_eq_zero] at hr
      exact hr
    have hα_int : IsIntegral F α := by
      refine ⟨P, ?_, by simp [P, eval₂_sub, eval₂_X_pow, eval₂_X, hα_root]⟩
      have hdeg_lt : (-(X : F[X])).degree < ((q ^ k : ℕ) : WithBot ℕ) := by
        rw [degree_neg, degree_X]
        exact WithBot.coe_lt_coe.2 (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q))
      rw [show P = X ^ (q ^ k) + (-X) by simp [P, sub_eq_add_neg]]
      exact monic_X_pow_add hdeg_lt
    set μ := minpoly F α
    have hμ_mon : μ.Monic := minpoly.monic hα_int
    have hμ_irr : Irreducible μ := minpoly.irreducible hα_int
    have hμ_deg_pos : 1 ≤ μ.natDegree := minpoly.natDegree_pos hα_int
    set d := μ.natDegree
    -- In `E`, `α` generates a field `K = F(α)` of cardinality `q ^ d`, so `α ^ (q ^ d) = α`.
    have hα_pow_d : α ^ (q ^ d) = α := by
      let K : IntermediateField F E := IntermediateField.adjoin F {α}
      have hfr : Module.finrank F K = d := IntermediateField.adjoin.finrank hα_int
      have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hα_int
      let : Fintype K := Fintype.ofFinite _
      have hcardK : Fintype.card K = q ^ d := by
        rw [Module.card_eq_pow_finrank (K := F) (V := K), hfr]
      let αK : K := ⟨α, IntermediateField.subset_adjoin F {α} rfl⟩
      have hpowK : αK ^ (q ^ d) = αK := by
        rw [← hcardK]
        exact FiniteField.pow_card αK
      exact congrArg Subtype.val hpowK
    -- Hence `α ^ (q ^ gcd d k) = α`.
    have hα_gcd : α ^ (q ^ Nat.gcd d k) = α := by
      have hpow_mul_step : ∀ a b : ℕ, α ^ (q ^ a) = α → α ^ (q ^ b) = α → α ^ (q ^ (a + b)) = α := by
        intro a b ha hb; rw [pow_add, pow_mul, ha, hb]
      have hpow_mod : ∀ a b : ℕ, 0 < b → α ^ (q ^ a) = α → α ^ (q ^ b) = α →
          α ^ (q ^ (a % b)) = α := by
        intro a b hb ha hb_eq
        have hmul_eq : ∀ t : ℕ, α ^ (q ^ (b * t)) = α := fun t => by
          induction t with
          | zero => simp
          | succ t ih => rw [Nat.mul_succ, add_comm]; exact hpow_mul_step _ _ hb_eq ih
        have hrem : α ^ (q ^ (a % b)) = α ^ (q ^ a) := by
          have : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
          calc α ^ (q ^ (a % b))
              = (α ^ (q ^ (b * (a / b)))) ^ (q ^ (a % b)) := by rw [hmul_eq (a / b)]
            _ = α ^ (q ^ (b * (a / b) + a % b)) := by rw [← pow_mul, ← pow_add]
            _ = α ^ (q ^ a) := by rw [← this]
        rw [hrem, ha]
      have hgcd_rec : ∀ a b : ℕ, α ^ (q ^ a) = α → α ^ (q ^ b) = α →
          α ^ (q ^ Nat.gcd a b) = α := by
        intro a b
        induction a, b using Nat.gcd.induction with
        | H0 b => intro _ hb; simpa using hb
        | H1 a b ha ih =>
          intro ha_eq hb_eq
          rw [Nat.gcd_rec a b]
          exact ih (hpow_mod b a ha hb_eq ha_eq) ha_eq
      exact hgcd_rec d k hα_pow_d hα_root
    -- Since `α ^ (q ^ g) = α` for `g = gcd(d, k)`, every element of `F(α)` is a root of
    -- `X ^ (q ^ g) - X`, so `q ^ d = |F(α)| ≤ q ^ g`, forcing `d = g` and hence `d ∣ k`.
    have hd_eq_k : d = k := by
      set g := Nat.gcd d k
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right d (by omega)
      have hd_le_g : d ≤ g := by
        let K : IntermediateField F E := IntermediateField.adjoin F {α}
        have hfr : Module.finrank F K = d := IntermediateField.adjoin.finrank hα_int
        have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hα_int
        let : Fintype K := Fintype.ofFinite _
        have hcardK : Fintype.card K = q ^ d := by
          rw [Module.card_eq_pow_finrank (K := F) (V := K), hfr]
        let f : E →+* E :=
          { toFun := fun x => x ^ (q ^ g)
            map_one' := one_pow _
            map_mul' := fun x y => mul_pow x y _
            map_zero' := zero_pow (pow_ne_zero g (by omega))
            map_add' := fun x y => by
              have hq_pow : ∃ t : ℕ, q ^ g = (ringChar F) ^ t := by
                have ⟨t₀, _, ht₀⟩ := FiniteField.card F (ringChar F)
                exact ⟨t₀.val * g, by rw [show q = (ringChar F) ^ t₀.val from ht₀, ← pow_mul]⟩
              obtain ⟨t, ht⟩ := hq_pow
              have : Fact (ringChar F).Prime :=
                ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right
                  (by intro h0
                      have ⟨t₀, _, ht₀⟩ := FiniteField.card F (ringChar F)
                      have hne : t₀.val ≠ 0 := t₀.ne_zero
                      rw [h0, zero_pow hne] at ht₀
                      have : Fintype.card F = 0 := by omega
                      exact Fintype.card_ne_zero this)⟩
              rw [ht, add_pow_char_pow] }
        have hfix_all : ∀ x ∈ K, f x = x := by
          let S_fix : IntermediateField F E :=
            { carrier := {x | f x = x}
              mul_mem' := fun hx hy => by change f _ = _; rw [map_mul, hx, hy]
              one_mem' := map_one f
              add_mem' := fun hx hy => by change f _ = _; rw [map_add, hx, hy]
              zero_mem' := map_zero f
              inv_mem' := fun _ hx => by change f _ = _; rw [map_inv₀, hx]
              algebraMap_mem' := fun c => by
                change (algebraMap F E c) ^ (q ^ g) = algebraMap F E c
                rw [← map_pow]
                have hcg : c ^ (q ^ g) = c := by
                  have hstep : ∀ t : ℕ, c ^ (q ^ t) = c := fun t => by
                    induction t with
                    | zero => simp
                    | succ t ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
                  exact hstep g
                rw [hcg] }
          have hsub : K ≤ S_fix := IntermediateField.adjoin_le_iff.2 (by
            rintro x (rfl : x = α); exact hα_gcd)
          exact fun x hx => hsub hx
        have hK_le : Fintype.card K ≤ q ^ g := by
          set Qg : E[X] := X ^ (q ^ g) - X
          have hQg_ne : Qg ≠ 0 := by
            intro h0
            have h1 : Qg.natDegree = q ^ g := by
              rw [show Qg = X ^ (q ^ g) - X from rfl, natDegree_sub_eq_left_of_natDegree_lt]
              · exact natDegree_X_pow _
              · rw [natDegree_X, natDegree_X_pow]
                exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q)
            rw [h0, natDegree_zero] at h1
            have := pow_pos (by omega : 0 < q) g; omega
          have hinj : Function.Injective (fun x : K => (⟨x.1, by
            rw [Multiset.mem_toFinset, mem_roots hQg_ne, IsRoot.def]
            simp only [Qg, eval_sub, eval_pow, eval_X, sub_eq_zero]
            exact hfix_all x.1 x.2⟩ : Qg.roots.toFinset)) := fun x y h =>
              Subtype.ext (by simpa using congrArg Subtype.val h)
          calc Fintype.card K ≤ Fintype.card Qg.roots.toFinset := Fintype.card_le_of_injective _ hinj
            _ = #Qg.roots.toFinset := Fintype.card_coe _
            _ ≤ Qg.roots.card := Multiset.toFinset_card_le _
            _ ≤ Qg.natDegree := card_roots' _
            _ ≤ q ^ g := (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X_pow]) (by
                rw [natDegree_X]; exact le_trans (by omega) (Nat.le_self_pow (by omega) q)))
        rw [hcardK] at hK_le
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < q)).1 hK_le
      have hd_dvd_k : d ∣ k := by
        have hdg : d = g := le_antisymm hd_le_g (Nat.le_of_dvd hμ_deg_pos (Nat.gcd_dvd_left d k))
        rw [hdg]; exact Nat.gcd_dvd_right d k
      by_contra hne
      obtain ⟨t, ht⟩ := hd_dvd_k
      have ht2 : 2 ≤ t := by
        by_contra hlt; interval_cases t
        · rw [mul_zero] at ht; omega
        · rw [mul_one] at ht; exact hne ht.symm
      have hd_le : d ≤ k / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.2 (by nlinarith)
      apply hαbad
      refine mem_biUnion.2 ⟨d, mem_Icc.2 ⟨hμ_deg_pos, hd_le⟩, ?_⟩
      rw [Multiset.mem_toFinset, mem_roots]
      · simp only [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, map_X,
          eval_sub, eval_pow, eval_X, sub_eq_zero]
        exact hα_pow_d
      · intro h0
        have h1 : (X ^ (q ^ d) - X : F[X]).natDegree = q ^ d := by
          rw [natDegree_sub_eq_left_of_natDegree_lt]
          · exact natDegree_X_pow _
          · rw [natDegree_X, natDegree_X_pow]
            exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q)
        have hne0 : (X ^ (q ^ d) - X : F[X]) ≠ 0 := fun hz => by
          rw [hz, natDegree_zero] at h1
          have := pow_pos (by omega : 0 < q) d; omega
        exact map_ne_zero hne0 h0
    exact (mem_monicIrredFinset_iff F).2 ⟨hμ_mon, hd_eq_k, hμ_irr⟩
  -- Each fiber of `α ↦ minpoly F α` has cardinality at most `k`.
  have hgood_card : #good ≤ k * #(monicIrredFinset F k) := by
    calc #good = ∑ μ ∈ monicIrredFinset F k, #(good.filter fun α => minpoly F α = μ) := by
          rw [← Finset.card_biUnion]
          · congr 1; ext α
            simp only [mem_biUnion, mem_filter]
            exact ⟨fun h => ⟨minpoly F α, hgood_minpoly α h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
          · intro μ₁ _ μ₂ _ hne
            change Disjoint (good.filter fun α => minpoly F α = μ₁)
              (good.filter fun α => minpoly F α = μ₂)
            rw [Finset.disjoint_left]
            intro α h1 h2
            exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
      _ ≤ ∑ μ ∈ monicIrredFinset F k, k := by
          refine Finset.sum_le_sum fun μ hμ => ?_
          obtain ⟨hmon, hdeg, _⟩ := (mem_monicIrredFinset_iff F).1 hμ
          have hsub : good.filter (fun α => minpoly F α = μ) ⊆
              (μ.map (algebraMap F E)).roots.toFinset := by
            intro α hα
            have hmin := (mem_filter.1 hα).2
            rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hmon.ne_zero), IsRoot.def, ← hmin]
            rw [eval_map, ← aeval_def]
            exact minpoly.aeval F α
          calc #(good.filter fun α => minpoly F α = μ)
              ≤ #(μ.map (algebraMap F E)).roots.toFinset := Finset.card_le_card hsub
            _ ≤ (μ.map (algebraMap F E)).roots.card := Multiset.toFinset_card_le _
            _ ≤ (μ.map (algebraMap F E)).natDegree := card_roots' _
            _ = k := by rw [natDegree_map, hdeg]
      _ = k * #(monicIrredFinset F k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit : #R ≤ #good + #bad := by
    have h1 : #good + #(R ∩ bad) = #R := Finset.card_sdiff_add_card_inter R bad
    have h2 : #(R ∩ bad) ≤ #bad := Finset.card_le_card Finset.inter_subset_right
    omega
  omega

/-- Simplified lower bound `q ^ k ≤ k * N_q(k) + 2 * q ^ (k / 2)` for every `k ≥ 1`. -/
lemma card_monicIrred_ge {k : ℕ} (hk : 1 ≤ k) :
    (Fintype.card F) ^ k ≤ k * #(monicIrredFinset F k) + 2 * (Fintype.card F) ^ (k / 2) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hgeom : ∑ d ∈ Icc 1 (k / 2), q ^ d ≤ 2 * q ^ (k / 2) := by
    have hsub : ∑ d ∈ Icc 1 (k / 2), q ^ d ≤ ∑ d ∈ range (k / 2 + 1), q ^ d :=
      Finset.sum_le_sum_of_subset fun d hd => mem_range.2 (by have := (mem_Icc.1 hd).2; omega)
    have hsum : (∑ d ∈ range (k / 2 + 1), q ^ d) * (q - 1) = q ^ (k / 2 + 1) - 1 := by
      have hind : ∀ t : ℕ, (∑ d ∈ range (t + 1), q ^ d) * (q - 1) = q ^ (t + 1) - 1 := fun t => by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_succ q (t + 1)]
          have h1 : 1 ≤ q ^ (t + 1) := pow_pos (lt_of_lt_of_le (by norm_num) hq) _
          have h2 : 1 ≤ q ^ (t + 1) * q := Nat.mul_pos h1 (lt_of_lt_of_le (by norm_num) hq)
          have hq1 : 1 ≤ q := Nat.le_of_lt hq
          zify [h1, hq1, h2]
          ring
      exact hind (k / 2)
    have h2 : ∑ d ∈ range (k / 2 + 1), q ^ d ≤ 2 * q ^ (k / 2) := by
      have hle : q ^ (k / 2 + 1) - 1 ≤ (2 * q ^ (k / 2)) * (q - 1) := by
        rw [pow_succ]
        have h1 : 1 ≤ q ^ (k / 2) := pow_pos (lt_of_lt_of_le (by norm_num) hq) _
        have h2 : 1 ≤ q ^ (k / 2) * q := Nat.mul_pos h1 (lt_of_lt_of_le (by norm_num) hq)
        have hq1 : 1 ≤ q := Nat.le_of_lt hq
        zify [hq1, h2]
        nlinarith
      exact Nat.le_of_mul_le_mul_right (hsum.le.trans hle) (by omega)
    exact hsub.trans h2
  exact (card_monicIrred_bound F hk).trans (Nat.add_le_add_left hgeom _)

/-- Exact count for `k = 2`: `2 * N_q(2) = q * (q - 1)`. -/
lemma card_monicIrred_two_ge :
    Fintype.card F * (Fintype.card F - 1) ≤ 2 * #(monicIrredFinset F 2) := by
  have h := card_monicIrred_bound F (k := 2) (by norm_num)
  have hsum : ∑ d ∈ Icc 1 (2 / 2), (Fintype.card F) ^ d = Fintype.card F := by simp
  rw [hsum] at h
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have : Fintype.card F * (Fintype.card F - 1) + Fintype.card F = (Fintype.card F) ^ 2 := by
    rw [sq, Nat.mul_sub_left_distrib, mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_self _)
  omega

/-- For every `2 ≤ k ≤ 50` and every finite field `F`, `q ^ k ≤ 100 * N_q(k)`. -/
lemma card_monicIrred_ge_one_percent {k : ℕ} (hk2 : 2 ≤ k) (hk50 : k ≤ 50) :
    (Fintype.card F) ^ k ≤ 100 * #(monicIrredFinset F k) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  by_cases h2 : k = 2
  · subst h2
    have h := card_monicIrred_two_ge F
    have hq2 : q ^ 2 ≤ 2 * (q * (q - 1)) := by
      have : 2 * (q * (q - 1)) = 2 * q ^ 2 - 2 * q := by
        rw [sq, Nat.mul_sub_left_distrib, mul_one, Nat.mul_sub_left_distrib]
      rw [this]; zify [show 2 * q ≤ 2 * q ^ 2 by nlinarith]; nlinarith
    nlinarith
  · by_cases h3 : k = 3
    · subst h3
      have h := card_monicIrred_ge F (k := 3) (by norm_num)
      simp only [show 3 / 2 = 1 by norm_num, pow_one] at h
      have h4 : 4 * q ≤ q ^ 3 := by
        have : 4 ≤ q ^ 2 := by nlinarith
        calc 4 * q ≤ q ^ 2 * q := Nat.mul_le_mul_right q this
          _ = q ^ 3 := by ring
      nlinarith
    · have hk4 : 4 ≤ k := by omega
      have h := card_monicIrred_ge F (by omega : 1 ≤ k)
      have hpow_half : 2 * q ^ (k / 2) ≤ q ^ k / 2 := by
        have hdiff : 2 ≤ k - k / 2 := by omega
        have hge4 : 4 ≤ q ^ (k - k / 2) :=
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
            _ ≤ q ^ (k - k / 2) := Nat.pow_le_pow_right (by omega) hdiff
        have hmul : 4 * q ^ (k / 2) ≤ q ^ k := by
          calc 4 * q ^ (k / 2) ≤ q ^ (k - k / 2) * q ^ (k / 2) := Nat.mul_le_mul_right _ hge4
            _ = q ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        omega
      have hhalf : q ^ k ≤ 2 * k * #(monicIrredFinset F k) := by
        change q ^ k ≤ k * #(monicIrredFinset F k) + 2 * q ^ (k / 2) at h
        rw [mul_assoc]
        omega
      have hle : 2 * k ≤ 100 := by omega
      exact hhalf.trans (Nat.mul_le_mul_right _ hle)

end IrredCount

/-! ## Babai–Sós Sidon set in `Additive (UnitSeries F (2 * k))` -/

section Sidon

variable (F : Type*) [Field F] [Fintype F]

/-- Normalised reciprocal `f.reverse` of a monic polynomial `f` (constant term `f.leadingCoeff = 1`). -/
noncomputable def normRecip (f : F[X]) : F[X] := f.reverse

omit [Fintype F] in
lemma normRecip_coeff_zero {f : F[X]} (hmon : f.Monic) :
    (normRecip F f).coeff 0 = 1 := by
  rw [normRecip, coeff_reverse, revAt_zero]
  exact hmon.leadingCoeff

omit [Fintype F] in
lemma normRecip_natDegree_le (f : F[X]) : (normRecip F f).natDegree ≤ f.natDegree :=
  reverse_natDegree_le f

omit [Fintype F] in
lemma normRecip_reverse {f : F[X]} (h0 : f.coeff 0 ≠ 0) :
    (normRecip F f).reverse = f := by
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    refine le_antisymm (reverse_natDegree_le f) (le_natDegree_of_ne_zero ?_)
    rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    exact h0
  ext j
  rw [normRecip, coeff_reverse, hrev_deg]
  by_cases hj : j ≤ f.natDegree
  · rw [revAt_le hj, coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj]
  · rw [revAt_eq_self_of_lt (by omega), coeff_reverse, revAt_eq_self_of_lt (by omega)]

omit [Fintype F] in
lemma coeff_zero_ne_zero_of_irred_natDegree_ge_two {f : F[X]} (hf : Irreducible f)
    (hdeg : 2 ≤ f.natDegree) : f.coeff 0 ≠ 0 := by
  intro h0
  have hdvd : (X : F[X]) ∣ f := X_dvd_iff.2 h0
  obtain ⟨q, hq⟩ := hdvd
  rcases hf.isUnit_or_isUnit hq with hX | hu
  · exact not_isUnit_X hX
  · have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hfdeg : f.natDegree ≤ 1 := by
      rw [hq]; exact natDegree_mul_le.trans (by simp [hq0])
    omega

/-- Embed a monic irreducible degree-`k` polynomial (`k ≥ 2`) into `UnitSeries F (2 * k)`. -/
noncomputable def embedIrred {k : ℕ} (_hk : 2 ≤ k) (f : monicIrredFinset F k) :
    Additive (UnitSeries F (2 * k)) :=
  Additive.ofMul (ofPoly F (normRecip F f.1)
    (normRecip_coeff_zero F ((mem_monicIrredFinset_iff F).1 f.2).1))

lemma embedIrred_mul_eq {k : ℕ} (hk : 2 ≤ k) {f₁ f₂ f₃ f₄ : monicIrredFinset F k}
    (heq : embedIrred F hk f₁ + embedIrred F hk f₂ = embedIrred F hk f₃ + embedIrred F hk f₄) :
    f₁.1 * f₂.1 = f₃.1 * f₄.1 := by
  have h1 := (mem_monicIrredFinset_iff F).1 f₁.2
  have h2 := (mem_monicIrredFinset_iff F).1 f₂.2
  have h3 := (mem_monicIrredFinset_iff F).1 f₃.2
  have h4 := (mem_monicIrredFinset_iff F).1 f₄.2
  have c1 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h1.2.2 (by omega)
  have c2 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h2.2.2 (by omega)
  have c3 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h3.2.2 (by omega)
  have c4 := coeff_zero_ne_zero_of_irred_natDegree_ge_two F h4.2.2 (by omega)
  have hmk : mkTrunc F (2 * k) (normRecip F f₁.1 * normRecip F f₂.1) =
      mkTrunc F (2 * k) (normRecip F f₃.1 * normRecip F f₄.1) := by
    have := congrArg (fun x : Additive (UnitSeries F (2 * k)) =>
      (((Additive.toMul x).1 : (TruncRing F (2 * k))ˣ) : TruncRing F (2 * k))) heq
    simpa [embedIrred, ofPoly_mul, coe_ofPoly] using this
  have hdvd : (X : F[X]) ^ (2 * k + 1) ∣
      normRecip F f₁.1 * normRecip F f₂.1 - normRecip F f₃.1 * normRecip F f₄.1 :=
    (mkTrunc_eq_iff F).1 hmk
  have hpoly : normRecip F f₁.1 * normRecip F f₂.1 = normRecip F f₃.1 * normRecip F f₄.1 := by
    by_contra hne
    have hlo : 2 * k + 1 ≤
        (normRecip F f₁.1 * normRecip F f₂.1 - normRecip F f₃.1 * normRecip F f₄.1).natDegree := by
      have := natDegree_le_of_dvd hdvd (sub_ne_zero.2 hne)
      rwa [natDegree_X_pow] at this
    have hhi :
        (normRecip F f₁.1 * normRecip F f₂.1 - normRecip F f₃.1 * normRecip F f₄.1).natDegree ≤ 2 * k := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by
          have d1 := (normRecip_natDegree_le F f₁.1).trans h1.2.1.le
          have d2 := (normRecip_natDegree_le F f₂.1).trans h2.2.1.le
          omega)
      · exact natDegree_mul_le.trans (by
          have d3 := (normRecip_natDegree_le F f₃.1).trans h3.2.1.le
          have d4 := (normRecip_natDegree_le F f₄.1).trans h4.2.1.le
          omega)
    omega
  have hrev := congrArg Polynomial.reverse hpoly
  rw [reverse_mul_of_domain, reverse_mul_of_domain,
    normRecip_reverse F c1, normRecip_reverse F c2,
    normRecip_reverse F c3, normRecip_reverse F c4] at hrev
  exact hrev

lemma embedIrred_inj {k : ℕ} (hk : 2 ≤ k) : Function.Injective (embedIrred F hk) := by
  intro f₁ f₂ heq
  apply Subtype.ext
  have hmul : f₁.1 * f₁.1 = f₂.1 * f₂.1 := embedIrred_mul_eq F hk (by rw [heq])
  have h1 := (mem_monicIrredFinset_iff F).1 f₁.2
  have h2 := (mem_monicIrredFinset_iff F).1 f₂.2
  have hdvd : f₁.1 ∣ f₂.1 * f₂.1 := ⟨f₁.1, hmul.symm⟩
  have hd : f₁.1 ∣ f₂.1 := (h1.2.2.prime.dvd_or_dvd hdvd).elim id id
  exact eq_of_monic_of_associated h1.1 h2.1 (h1.2.2.associated_of_dvd h2.2.2 hd)

/-- **Babai–Sós Sidon set in `Additive (UnitSeries F (2 * k))`:** for every finite field `F` and
every `k ≥ 2`, the image of `monicIrredFinset F k` under `embedIrred` is a Babai–Sós Sidon set
of cardinality `#(monicIrredFinset F k)`. -/
theorem exists_isBabaiSosSidon_unitSeries {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Finset (Additive (UnitSeries F (2 * k))),
      S.IsBabaiSosSidon ∧ #S = #(monicIrredFinset F k) := by
  classical
  let S : Finset (Additive (UnitSeries F (2 * k))) :=
    (univ : Finset (monicIrredFinset F k)).image (embedIrred F hk)
  refine ⟨S, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum
    obtain ⟨f₁, -, rfl⟩ := mem_image.1 hx₁
    obtain ⟨f₂, -, rfl⟩ := mem_image.1 hx₂
    obtain ⟨f₃, -, rfl⟩ := mem_image.1 hx₃
    obtain ⟨f₄, -, rfl⟩ := mem_image.1 hx₄
    have hmul : f₁.1 * f₂.1 = f₃.1 * f₄.1 := embedIrred_mul_eq F hk hsum
    have h1 := (mem_monicIrredFinset_iff F).1 f₁.2
    have h2 := (mem_monicIrredFinset_iff F).1 f₂.2
    have h3 := (mem_monicIrredFinset_iff F).1 f₃.2
    have h4 := (mem_monicIrredFinset_iff F).1 f₄.2
    have hdvd : f₁.1 ∣ f₃.1 * f₄.1 := ⟨f₂.1, hmul.symm⟩
    rcases h1.2.2.prime.dvd_or_dvd hdvd with hd3 | hd4
    · have hf13 : f₁.1 = f₃.1 :=
        eq_of_monic_of_associated h1.1 h3.1 (h1.2.2.associated_of_dvd h3.2.2 hd3)
      have hf24 : f₂.1 = f₄.1 := mul_left_cancel₀ h3.1.ne_zero (by rwa [hf13] at hmul)
      left; exact ⟨congrArg (embedIrred F hk) (Subtype.ext hf13),
        congrArg (embedIrred F hk) (Subtype.ext hf24)⟩
    · have hf14 : f₁.1 = f₄.1 :=
        eq_of_monic_of_associated h1.1 h4.1 (h1.2.2.associated_of_dvd h4.2.2 hd4)
      have hf23 : f₂.1 = f₃.1 :=
        mul_left_cancel₀ h4.1.ne_zero (by rw [mul_comm f₃.1 f₄.1, hf14] at hmul; exact hmul)
      right; left; exact ⟨congrArg (embedIrred F hk) (Subtype.ext hf14),
        congrArg (embedIrred F hk) (Subtype.ext hf23)⟩
  · rw [card_image_of_injective _ (embedIrred_inj F hk), card_univ, Fintype.card_coe]

/-- **Quantitative Sidon theorem for the mixed-exponent `p`-group**
`∏_{1 ≤ i ≤ 2k, p ∤ i} (ℤ / p ^ (Nat.log p (2k / i) + 1)) ^ m`:
for every prime `p`, every `m ≥ 1`, and every `2 ≤ k ≤ 50`, this group (of order `p ^ (2 * k * m)`)
contains a Babai–Sós Sidon set `S` with `p ^ (k * m) ≤ 100 * |S|`. -/
theorem exists_isBabaiSosSidon_unitSeries_pi {p m k : ℕ} (hp : p.Prime)
    (hk2 : 2 ≤ k) (hk50 : k ≤ 50) :
    ∃ S : Finset ((i : (Icc 1 (2 * k)).filter (fun i => ¬ p ∣ i)) →
        Fin m → ZMod (p ^ (Nat.log p (2 * k / (i : ℕ)) + 1))),
      S.IsBabaiSosSidon ∧ p ^ (k * m) ≤ 100 * #S := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨{0}, ?_, by simp⟩
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ _
    simp only [mem_singleton] at hx₁ hx₂ hx₃ hx₄
    left; exact ⟨hx₁.trans hx₃.symm, hx₂.trans hx₄.symm⟩
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  have : CharP F p := inferInstance
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = p ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card p m hm)
  obtain ⟨e⟩ := unitSeries_addEquiv_pi (F := F) hp hFcard (2 * k)
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_unitSeries F hk2
  refine ⟨S.image e, hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective _ e.injective, hScard]
  have hbnd := card_monicIrred_ge_one_percent F hk2 hk50
  rwa [hFcard, ← pow_mul, mul_comm m k] at hbnd

/-- Helper: transport `ZMod a` to `ZMod b` along `a = b` as an additive equivalence. -/
private def zmodCastAddEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl _

private lemma zmodCastAddEquiv_comp {a b : ℕ} (h : a = b) (h' : b = a) (x : ZMod a) :
    zmodCastAddEquiv h' (zmodCastAddEquiv h x) = x := by
  subst h; rfl

private lemma zmodCastAddEquiv_map_add {a b : ℕ} (h : a = b) (x y : ZMod a) :
    zmodCastAddEquiv h (x + y) = zmodCastAddEquiv h x + zmodCastAddEquiv h y := by
  subst h; rfl

/-- Showcase 1 (`p = 2, k = 2`): for every `m ≥ 1`, `(ℤ / 8)^m × (ℤ / 2)^m` (order `2 ^ (4 m)`)
has a Babai–Sós Sidon set `S` with `4 ^ m - 2 ^ m ≤ 2 * |S|` (in particular `4 ^ m ≤ 4 * |S|`). -/
theorem exists_isBabaiSosSidon_pi_zmod_eight_prod_two (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset ((Fin m → ZMod 8) × (Fin m → ZMod 2)),
      S.IsBabaiSosSidon ∧ 4 ^ m - 2 ^ m ≤ 2 * #S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 2 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m hm.ne')
  obtain ⟨e⟩ := unitSeries_addEquiv_pi (F := F) Nat.prime_two hFcard 4
  let T := (Icc 1 4).filter (fun i => ¬ 2 ∣ i)
  have h1 : (1 : ℕ) ∈ T := by decide
  have h3 : (3 : ℕ) ∈ T := by decide
  have hlog1 : 2 ^ (Nat.log 2 (4 / 1) + 1) = 8 := by decide
  have hlog3 : 2 ^ (Nat.log 2 (4 / 3) + 1) = 2 := by decide
  have hmem : ∀ i : T, i.val = 1 ∨ i.val = 3 := fun ⟨i, hi⟩ => by
    have : i ∈ ({1, 3} : Finset ℕ) := by
      have heq : T = {1, 3} := by decide
      rwa [← heq]
    simpa using this
  let eOut : ((i : T) → Fin m → ZMod (2 ^ (Nat.log 2 (4 / (i : ℕ)) + 1))) ≃+
      ((Fin m → ZMod 8) × (Fin m → ZMod 2)) :=
    { toFun := fun f =>
        (fun j => zmodCastAddEquiv hlog1 (f ⟨1, h1⟩ j),
         fun j => zmodCastAddEquiv hlog3 (f ⟨3, h3⟩ j))
      invFun := fun p i j =>
        if hi : i.val = 1 then
          zmodCastAddEquiv (by rw [hi]; exact hlog1.symm) (p.1 j)
        else
          have hi3 : i.val = 3 := (hmem i).resolve_left hi
          zmodCastAddEquiv (by rw [hi3]; exact hlog3.symm) (p.2 j)
      left_inv := fun f => funext fun i => funext fun j => by
        rcases hmem i with hi | hi
        · have heq : i = ⟨1, h1⟩ := Subtype.ext hi; subst heq
          simp only [↓reduceDIte]; exact zmodCastAddEquiv_comp hlog1 _ _
        · have heq : i = ⟨3, h3⟩ := Subtype.ext hi; subst heq
          simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          exact zmodCastAddEquiv_comp hlog3 _ _
      right_inv := fun ⟨a, b⟩ =>
        Prod.ext (funext fun _ => by dsimp only; simp only [↓reduceDIte]; exact zmodCastAddEquiv_comp _ hlog1 _)
          (funext fun _ => by dsimp only; simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceDIte]; exact zmodCastAddEquiv_comp _ hlog3 _)
      map_add' := fun f g => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · simp only [Prod.fst_add, Pi.add_apply]; convert zmodCastAddEquiv_map_add hlog1 _ _
        · simp only [Prod.snd_add, Pi.add_apply]; convert zmodCastAddEquiv_map_add hlog3 _ _ }
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_unitSeries F (k := 2) (by norm_num)
  refine ⟨S.image (e.trans eOut), hS.image_of_injective _ (e.trans eOut).injective, ?_⟩
  rw [card_image_of_injective _ (e.trans eOut).injective, hScard]
  have hbnd := card_monicIrred_two_ge F
  rw [hFcard] at hbnd
  have heq_sub : 2 ^ m * (2 ^ m - 1) = 4 ^ m - 2 ^ m := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← mul_pow]; norm_num
  rwa [heq_sub] at hbnd

/-- Showcase 2 (`p = 3, k = 2`): for every `m ≥ 1`, `(ℤ / 9)^m × (ℤ / 3)^{2m}` (order `3 ^ (4 m)`)
has a Babai–Sós Sidon set `S` with `9 ^ m - 3 ^ m ≤ 2 * |S|`. -/
theorem exists_isBabaiSosSidon_pi_zmod_nine_prod_three (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset ((Fin m → ZMod 9) × (Fin m → ZMod 3) × (Fin m → ZMod 3)),
      S.IsBabaiSosSidon ∧ 9 ^ m - 3 ^ m ≤ 2 * #S := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := GaloisField 3 m
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 3 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 m hm.ne')
  obtain ⟨e⟩ := unitSeries_addEquiv_pi (F := F) Nat.prime_three hFcard 4
  let T := (Icc 1 4).filter (fun i => ¬ 3 ∣ i)
  have h1 : (1 : ℕ) ∈ T := by decide
  have h2 : (2 : ℕ) ∈ T := by decide
  have h4 : (4 : ℕ) ∈ T := by decide
  have hlog1 : 3 ^ (Nat.log 3 (4 / 1) + 1) = 9 := by decide
  have hlog2 : 3 ^ (Nat.log 3 (4 / 2) + 1) = 3 := by decide
  have hlog4 : 3 ^ (Nat.log 3 (4 / 4) + 1) = 3 := by decide
  have hmem : ∀ i : T, i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := fun ⟨i, hi⟩ => by
    have : i ∈ ({1, 2, 4} : Finset ℕ) := by
      have heq : T = {1, 2, 4} := by decide
      rwa [← heq]
    simpa using this
  let eOut : ((i : T) → Fin m → ZMod (3 ^ (Nat.log 3 (4 / (i : ℕ)) + 1))) ≃+
      ((Fin m → ZMod 9) × (Fin m → ZMod 3) × (Fin m → ZMod 3)) :=
    { toFun := fun f =>
        (fun j => zmodCastAddEquiv hlog1 (f ⟨1, h1⟩ j),
         fun j => zmodCastAddEquiv hlog2 (f ⟨2, h2⟩ j),
         fun j => zmodCastAddEquiv hlog4 (f ⟨4, h4⟩ j))
      invFun := fun p i j =>
        if hi1 : i.val = 1 then
          zmodCastAddEquiv (by rw [hi1]; exact hlog1.symm) (p.1 j)
        else if hi2 : i.val = 2 then
          zmodCastAddEquiv (by rw [hi2]; exact hlog2.symm) (p.2.1 j)
        else
          have hi4 : i.val = 4 := ((hmem i).resolve_left hi1).resolve_left hi2
          zmodCastAddEquiv (by rw [hi4]; exact hlog4.symm) (p.2.2 j)
      left_inv := fun f => funext fun i => funext fun j => by
        rcases hmem i with hi | hi | hi
        · have heq : i = ⟨1, h1⟩ := Subtype.ext hi; subst heq
          simp only [↓reduceDIte]; exact zmodCastAddEquiv_comp hlog1 _ _
        · have heq : i = ⟨2, h2⟩ := Subtype.ext hi; subst heq
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          exact zmodCastAddEquiv_comp hlog2 _ _
        · have heq : i = ⟨4, h4⟩ := Subtype.ext hi; subst heq
          simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, ↓reduceDIte]
          exact zmodCastAddEquiv_comp hlog4 _ _
      right_inv := fun ⟨a, b, c⟩ =>
        Prod.ext (funext fun _ => by dsimp only; simp only [↓reduceDIte]; exact zmodCastAddEquiv_comp _ hlog1 _)
          (Prod.ext
            (funext fun _ => by dsimp only; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]; exact zmodCastAddEquiv_comp _ hlog2 _)
            (funext fun _ => by dsimp only; simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, ↓reduceDIte]; exact zmodCastAddEquiv_comp _ hlog4 _))
      map_add' := fun f g => by
        refine Prod.ext (funext fun j => ?_)
          (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
        · simp only [Prod.fst_add, Pi.add_apply]; convert zmodCastAddEquiv_map_add hlog1 _ _
        · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; convert zmodCastAddEquiv_map_add hlog2 _ _
        · simp only [Prod.snd_add, Pi.add_apply]; convert zmodCastAddEquiv_map_add hlog4 _ _ }
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_unitSeries F (k := 2) (by norm_num)
  refine ⟨S.image (e.trans eOut), hS.image_of_injective _ (e.trans eOut).injective, ?_⟩
  rw [card_image_of_injective _ (e.trans eOut).injective, hScard]
  have hbnd := card_monicIrred_two_ge F
  rw [hFcard] at hbnd
  have heq_sub : 3 ^ m * (3 ^ m - 1) = 9 ^ m - 3 ^ m := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← mul_pow]; norm_num
  rwa [heq_sub] at hbnd

/-- Showcase 3 (`p = 5, k = 3`): for every `m ≥ 1`, `(ℤ / 25)^m × (ℤ / 5)^{4m}` (order `5 ^ (6 m)`)
has a Babai–Sós Sidon set `S` with `125 ^ m ≤ 100 * |S|` — the first unbounded-rank `(ℤ / 25)^m`
family in this repository. -/
theorem exists_isBabaiSosSidon_pi_zmod_25_prod_five (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset ((Fin m → ZMod 25) × (Fin 4 → Fin m → ZMod 5)),
      S.IsBabaiSosSidon ∧ 125 ^ m ≤ 100 * #S := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 m
  let : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 5 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 5 m hm.ne')
  obtain ⟨e⟩ := unitSeries_addEquiv_pi (F := F) (by decide) hFcard 6
  let T := (Icc 1 6).filter (fun i => ¬ 5 ∣ i)
  have hmem : ∀ i : T, i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 6 := fun ⟨i, hi⟩ => by
    have : i ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
      have heq : T = {1, 2, 3, 4, 6} := by decide
      rwa [← heq]
    simpa using this
  let tIdx (l : Fin 4) : T := match l with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨6, by decide⟩
  have hlog1 : 5 ^ (Nat.log 5 (6 / 1) + 1) = 25 := by decide
  have hlog_other : ∀ l : Fin 4, 5 ^ (Nat.log 5 (6 / (tIdx l).val) + 1) = 5 := by decide
  let eOut : ((i : T) → Fin m → ZMod (5 ^ (Nat.log 5 (6 / (i : ℕ)) + 1))) ≃+
      ((Fin m → ZMod 25) × (Fin 4 → Fin m → ZMod 5)) :=
    { toFun := fun f =>
        (fun j => zmodCastAddEquiv hlog1 (f ⟨1, by decide⟩ j),
         fun l j => zmodCastAddEquiv (hlog_other l) (f (tIdx l) j))
      invFun := fun p i j =>
        if hi1 : i.val = 1 then
          zmodCastAddEquiv (by rw [hi1]; exact hlog1.symm) (p.1 j)
        else if hi2 : i.val = 2 then
          zmodCastAddEquiv (by rw [hi2]; exact (hlog_other 0).symm) (p.2 0 j)
        else if hi3 : i.val = 3 then
          zmodCastAddEquiv (by rw [hi3]; exact (hlog_other 1).symm) (p.2 1 j)
        else if hi4 : i.val = 4 then
          zmodCastAddEquiv (by rw [hi4]; exact (hlog_other 2).symm) (p.2 2 j)
        else
          have hi6 : i.val = 6 :=
            ((((hmem i).resolve_left hi1).resolve_left hi2).resolve_left hi3).resolve_left hi4
          zmodCastAddEquiv (by rw [hi6]; exact (hlog_other 3).symm) (p.2 3 j)
      left_inv := fun f => funext fun i => funext fun j => by
        rcases hmem i with hi | hi | hi | hi | hi
        · have heq : i = ⟨1, by decide⟩ := Subtype.ext hi; subst heq
          simp only [↓reduceDIte]; exact zmodCastAddEquiv_comp hlog1 _ _
        · have heq : i = tIdx 0 := Subtype.ext hi; subst heq
          simp only [tIdx, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          exact zmodCastAddEquiv_comp (hlog_other 0) _ _
        · have heq : i = tIdx 1 := Subtype.ext hi; subst heq
          simp only [tIdx, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte]
          exact zmodCastAddEquiv_comp (hlog_other 1) _ _
        · have heq : i = tIdx 2 := Subtype.ext hi; subst heq
          simp only [tIdx, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
            show (4 : ℕ) ≠ 3 by decide, ↓reduceDIte]
          exact zmodCastAddEquiv_comp (hlog_other 2) _ _
        · have heq : i = tIdx 3 := Subtype.ext hi; subst heq
          simp only [tIdx, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
            show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, ↓reduceDIte]
          exact zmodCastAddEquiv_comp (hlog_other 3) _ _
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun j => ?_) (funext fun l => funext fun j => ?_)
        · dsimp only; simp only [↓reduceDIte]; exact zmodCastAddEquiv_comp _ hlog1 _
        · fin_cases l
          · dsimp only [tIdx]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
            exact zmodCastAddEquiv_comp _ (hlog_other 0) _
          · dsimp only [tIdx]; simp only [show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte]
            exact zmodCastAddEquiv_comp _ (hlog_other 1) _
          · dsimp only [tIdx]; simp only [show (4 : ℕ) ≠ 1 by decide,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceDIte]
            exact zmodCastAddEquiv_comp _ (hlog_other 2) _
          · dsimp only [tIdx]; simp only [show (6 : ℕ) ≠ 1 by decide,
              show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide,
              show (6 : ℕ) ≠ 4 by decide, ↓reduceDIte]
            exact zmodCastAddEquiv_comp _ (hlog_other 3) _
      map_add' := fun f g => by
        refine Prod.ext (funext fun j => ?_) (funext fun l => funext fun j => ?_)
        · simp only [Prod.fst_add, Pi.add_apply]; convert zmodCastAddEquiv_map_add hlog1 _ _
        · simp only [Prod.snd_add, Pi.add_apply]; exact zmodCastAddEquiv_map_add (hlog_other l) _ _ }
  obtain ⟨S, hS, hScard⟩ := exists_isBabaiSosSidon_unitSeries F (k := 3) (by norm_num)
  refine ⟨S.image (e.trans eOut), hS.image_of_injective _ (e.trans eOut).injective, ?_⟩
  rw [card_image_of_injective _ (e.trans eOut).injective, hScard]
  have hbnd := card_monicIrred_ge_one_percent F (k := 3) (by norm_num) (by norm_num)
  rw [hFcard, ← pow_mul, mul_comm m 3, pow_mul] at hbnd
  simpa using hbnd

end Sidon

end SidonUnitSeries
