module

public import MusicConjectures.Chords.SidonEllipticOdd
public import MusicConjectures.Chords.SidonTwistedTwo

/-!
# Complete elliptic `J_{2O}(W)` dichotomy and explicit curve witnesses

This file finishes the unconditional classification of `GenJacTwo W` for **every** elliptic curve
`W : WeierstrassCurve.Affine F` (`[W.IsElliptic]`) over **every** finite field `F` of **every**
prime characteristic `p` (both `p = 2` and odd `p ≥ 3`), and instantiates it on three concrete
curves:

1. **All-characteristic dichotomy (`all_primes_genJacTwo_dichotomy`):**
   * Removes the `W.a₃ = 0`, `W.a₄ = 0` restriction from `char2_ordinary_genJacTwo_addEquiv`:
     in characteristic `2`, if `[W.IsElliptic]` and `2 ∣ |W.Point|`, then `W.a₁ ≠ 0` automatically
     (otherwise `W.a₃ = 0` and `W.Δ = 0`), the unique `2`-torsion point has `x₀ = W.a₃ / W.a₁`,
     and `(2 • ⟨P₀, 0⟩).val = -W.a₁ ≠ 0`.
   * Combined with `GenJacTwo.addEquivProd` (`p ∤ |W.Point|`) and `odd_prime_genJacTwo_addEquiv`
     (`p ≥ 3`, `p ∣ |W.Point|`), every elliptic curve over `𝔽_{p^m}` satisfies either
     `GenJacTwo W ≃+ W.Point × F` (when `p ∤ |W.Point|`) or
     `GenJacTwo W ≃+ B_M × ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p)` (when
     `|W.Point| = p ^ r * M`, `1 ≤ r`, `¬ p ∣ M`).

2. **Explicit witnesses:**
   * `𝔽₅`, `y² = x³ + 3 x + 2`: `|E(𝔽₅)| = 5`, `GenJacTwo E ≃+ ZMod 25`, Sidon set `4 ≤ 2 · |S|`.
   * `𝔽₁₆ = 𝔽₂[t] / (t⁴ + t + 1)` (reusing `TwistedProd.F16`), Koblitz curve
     `E₀ : y² + x y = x³ + 1`: `|E₀(𝔽₁₆)| = 16`, `GenJacTwo E₀ ≃+ ZMod 32 × (Fin 3 → ZMod 2)`,
     Sidon set `15 ≤ 2 · |S|`.
   * `𝔽₂₅ = 𝔽₅[t] / (t² - 3)`, `y² = x³ + 2 x + t`: `|E(𝔽₂₅)| = 25`,
     `GenJacTwo E ≃+ ZMod 125 × ZMod 5`, Sidon set `24 ≤ 2 · |S|`.
-/

@[expose] public section

open Finset

namespace WeierstrassCurve.Affine

section AllCharDichotomy

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

omit [DecidableEq F] in
/-- Helper: in characteristic `2`, `W.a₁ = 0` and `W.a₃ = 0` force `W.Δ = 0`. -/
private lemma char2_Δ_eq_zero_of_a1_a3 [CharP F 2] (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) :
    W.Δ = 0 := by
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h4 : (4 : F) = 0 := by linear_combination 2 * hchar
  have hb2 : W.b₂ = 0 := by simp [b₂, ha₁, h4]
  have hb4 : W.b₄ = 0 := by simp [b₄, ha₁, hchar]
  have hb6 : W.b₆ = 0 := by simp [b₆, ha₃, h4]
  simp [Δ, hb2, hb4, hb6]

/-- In characteristic `2`, an elliptic curve with `W.a₁ = 0` has no nonzero `2`-torsion points
(if one existed then `W.a₃ = 0`, forcing `W.Δ = 0`). -/
theorem char2_a1_eq_zero_two_torsion_trivial [W.IsElliptic] [CharP F 2] (ha₁ : W.a₁ = 0)
    {P : W.Point} (h2P : 2 • P = 0) : P = 0 := by
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rcases P with _ | ⟨x, y, hP⟩
  · rfl
  · exfalso
    have hneg : Point.some x y hP = -Point.some x y hP :=
      eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])
    have hy_neg : y = W.negY x y :=
      congrArg (fun p : W.Point => match p with | .zero => 0 | .some _ y' _ => y') hneg
    have ha₃ : W.a₃ = 0 := by
      simp only [negY, ha₁, zero_mul, sub_zero] at hy_neg
      linear_combination hy_neg - y * hchar
    exact W.isUnit_Δ.ne_zero (char2_Δ_eq_zero_of_a1_a3 W ha₁ ha₃)

/-- In characteristic `2`, an elliptic curve with `W.a₁ = 0` has odd order. -/
theorem char2_a1_eq_zero_not_two_dvd_card [W.IsElliptic] [CharP F 2] [Fintype W.Point]
    (ha₁ : W.a₁ = 0) : ¬ 2 ∣ Fintype.card W.Point := by
  intro hdvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hord⟩ := exists_prime_addOrderOf_dvd_card (G := W.Point) 2 hdvd
  have h2P : 2 • P = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero P
  have hP0 : P = 0 := char2_a1_eq_zero_two_torsion_trivial W ha₁ h2P
  rw [hP0, addOrderOf_zero] at hord
  norm_num at hord

/-- Helper: in characteristic `2`, any solution of an elliptic Weierstrass equation is
nonsingular. -/
lemma char2_nonsingular_of_equation [W.IsElliptic] [CharP F 2]
    {x₀ y₀ : F} (heq : W.Equation x₀ y₀) : W.Nonsingular x₀ y₀ := by
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h4 : (4 : F) = 0 := by linear_combination 2 * hchar
  have h8 : (8 : F) = 0 := by linear_combination 4 * hchar
  have h9 : (9 : F) = 1 := by linear_combination 4 * hchar
  have h27 : (27 : F) = 1 := by linear_combination 13 * hchar
  refine (W.nonsingular_iff x₀ y₀).2 ⟨heq, ?_⟩
  by_contra hsing
  push Not at hsing
  obtain ⟨hdx, hdy⟩ := hsing
  have hlin : W.a₁ * x₀ + W.a₃ = 0 := by
    linear_combination hdy - y₀ * hchar
  have hΔ0 : W.Δ = 0 := by
    by_cases ha₁ : W.a₁ = 0
    · have ha₃ : W.a₃ = 0 := by rw [ha₁, zero_mul, zero_add] at hlin; exact hlin
      exact char2_Δ_eq_zero_of_a1_a3 W ha₁ ha₃
    · have ha₃_eq : W.a₃ = -W.a₁ * x₀ := by linear_combination hlin
      have heq' : y₀ ^ 2 = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ := by
        have hPe := (W.equation_iff x₀ y₀).1 heq
        linear_combination hPe - y₀ * hlin
      have hdx' : W.a₄ = W.a₁ * y₀ - x₀ ^ 2 := by
        have : W.a₁ * y₀ = x₀ ^ 2 + W.a₄ := by
          linear_combination hdx + (x₀ ^ 2 + W.a₂ * x₀) * hchar
        linear_combination -this
      have ha₆_eq : W.a₆ = y₀ ^ 2 - x₀ ^ 3 - W.a₂ * x₀ ^ 2 - W.a₄ * x₀ := by
        linear_combination -heq'
      have hb2 : W.b₂ = W.a₁ ^ 2 := by simp [b₂, h4]
      have hb4 : W.b₄ = W.a₁ * W.a₃ := by simp [b₄, hchar]
      have hb6 : W.b₆ = W.a₃ ^ 2 := by simp [b₆, h4]
      have hb8 : W.b₈ = W.a₁ ^ 2 * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2 := by
        simp [b₈, h4]
      rw [Δ, hb2, hb4, hb6, hb8, h8, h9, h27, ha₆_eq, hdx', ha₃_eq]
      have hfac : -(W.a₁ ^ 2) ^ 2 *
          (W.a₁ ^ 2 * (y₀ ^ 2 - x₀ ^ 3 - W.a₂ * x₀ ^ 2 - (W.a₁ * y₀ - x₀ ^ 2) * x₀) -
            W.a₁ * (-W.a₁ * x₀) * (W.a₁ * y₀ - x₀ ^ 2) + W.a₂ * (-W.a₁ * x₀) ^ 2 -
            (W.a₁ * y₀ - x₀ ^ 2) ^ 2) -
          0 * (W.a₁ * (-W.a₁ * x₀)) ^ 3 - 1 * ((-W.a₁ * x₀) ^ 2) ^ 2 +
          1 * W.a₁ ^ 2 * (W.a₁ * (-W.a₁ * x₀)) * (-W.a₁ * x₀) ^ 2 =
          2 * (-W.a₁ ^ 5 * x₀ ^ 2 * y₀) := by ring
      rw [hfac, hchar, zero_mul]
  exact W.isUnit_Δ.ne_zero hΔ0

/-- Helper: in characteristic `≠ 2, 3`, any solution of an elliptic short Weierstrass curve
`y² = x³ + a x + b` is nonsingular. -/
lemma short_nonsingular_of_equation [W.IsElliptic] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) [CharP F p]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    {x₀ y₀ : F} (heq : W.Equation x₀ y₀) : W.Nonsingular x₀ y₀ := by
  have h2ne : (2 : F) ≠ 0 := fun h0 =>
    hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p ((CharP.cast_eq_zero_iff F p 2).1 h0)).resolve_left hp.ne_one)
  have h3ne : (3 : F) ≠ 0 := fun h0 =>
    hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p ((CharP.cast_eq_zero_iff F p 3).1 h0)).resolve_left hp.ne_one)
  refine (W.nonsingular_iff x₀ y₀).2 ⟨heq, ?_⟩
  by_contra hsing
  push Not at hsing
  obtain ⟨hdx, hdy⟩ := hsing
  have hy0 : y₀ = 0 := by
    simp only [ha₁, ha₃, zero_mul, sub_zero] at hdy
    have : 2 * y₀ = 0 := by linear_combination hdy
    exact (mul_eq_zero.1 this).resolve_left h2ne
  have hPe : x₀ ^ 3 + W.a₄ * x₀ + W.a₆ = 0 := by
    have h := (W.equation_iff x₀ y₀).1 heq
    simp only [ha₁, ha₂, ha₃, hy0, zero_mul, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    exact h.symm
  have hd : 3 * x₀ ^ 2 + W.a₄ = 0 := by
    simp only [ha₁, ha₂, hy0, zero_mul, mul_zero, add_zero] at hdx
    exact hdx.symm
  have hΔ0 : W.Δ = 0 := by
    simp only [Δ, b₂, b₄, b₆, b₈, ha₁, ha₂, ha₃]
    have ha4 : W.a₄ = -3 * x₀ ^ 2 := by linear_combination hd
    have ha6 : W.a₆ = 2 * x₀ ^ 3 := by linear_combination hPe - x₀ * hd
    rw [ha4, ha6]; ring
  exact W.isUnit_Δ.ne_zero hΔ0

/-- In characteristic `2`, **every** elliptic curve with `W.a₁ ≠ 0` over a finite field has a
unique nonzero `2`-torsion point `P₀ = (W.a₃ / W.a₁, y₀)`, and `2 • ⟨P₀, 0⟩ = ⟨0, -W.a₁⟩`. -/
theorem char2_two_torsion_of_a1_ne_zero [W.IsElliptic] [CharP F 2] [Finite F] (ha₁ : W.a₁ ≠ 0) :
    ∃ (P₀ : W.Point), P₀ ≠ 0 ∧ 2 • P₀ = 0 ∧
      (∀ P : W.Point, 2 • P = 0 → P = 0 ∨ P = P₀) ∧
      2 • (⟨P₀, 0⟩ : GenJacTwo W) = ⟨0, -W.a₁⟩ := by
  have hchar : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsq_inj : Function.Injective (fun y : F => y ^ 2) := fun a b hab => by
    have : (a - b) ^ 2 = 0 := by linear_combination hab + b * (b - a) * hchar
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 this)
  set x₀ : F := W.a₃ / W.a₁
  have hlin : W.a₁ * x₀ + W.a₃ = 0 := by
    simp only [x₀, mul_div_cancel₀ _ ha₁]
    linear_combination W.a₃ * hchar
  set c₀ : F := x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆
  obtain ⟨y₀, hy₀⟩ := (Finite.injective_iff_surjective.1 hsq_inj) c₀
  change y₀ ^ 2 = c₀ at hy₀
  have heq : W.Equation x₀ y₀ :=
    (WeierstrassCurve.Affine.equation_iff x₀ y₀).2 (by
      calc y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀
          = y₀ ^ 2 + (W.a₁ * x₀ + W.a₃) * y₀ := by ring
        _ = c₀ := by rw [hlin, zero_mul, add_zero, hy₀])
  have hns : W.Nonsingular x₀ y₀ := char2_nonsingular_of_equation W heq
  have hnegY0 : W.negY x₀ y₀ = y₀ := by
    simp only [negY]
    linear_combination -hlin - y₀ * hchar
  refine ⟨Point.some x₀ y₀ hns, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · rw [two_nsmul]; exact Point.add_of_Y_eq rfl hnegY0.symm
  · intro P h2P
    rcases P with _ | ⟨x, y, hP⟩
    · exact .inl rfl
    · right
      have hneg : Point.some x y hP = -Point.some x y hP :=
        eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])
      have hy_neg : y = W.negY x y :=
        congrArg (fun p : W.Point => match p with | .zero => 0 | .some _ y' _ => y') hneg
      have hlin_x : W.a₁ * x + W.a₃ = 0 := by
        simp only [negY] at hy_neg
        linear_combination hy_neg - y * hchar
      have hx_eq : x = x₀ := by
        have : W.a₁ * x = W.a₁ * x₀ := by linear_combination hlin_x - hlin
        exact mul_left_cancel₀ ha₁ this
      have hyeq : y ^ 2 = y₀ ^ 2 := by
        have hPe := (WeierstrassCurve.Affine.equation_iff x y).1 hP.left
        rw [hx_eq] at hPe
        calc y ^ 2 = y ^ 2 + (W.a₁ * x₀ + W.a₃) * y := by rw [hlin, zero_mul, add_zero]
          _ = y ^ 2 + W.a₁ * x₀ * y + W.a₃ * y := by ring
          _ = c₀ := hPe
          _ = y₀ ^ 2 := hy₀.symm
      have hy_eq : y = y₀ := hsq_inj hyeq
      subst hx_eq; subst hy_eq; rfl
  · rw [two_nsmul]
    ext
    · exact Point.add_of_Y_eq rfl hnegY0.symm
    · simp only [GenJacTwo.val_add, zero_add]
      rw [pointSlope, ite_eq_left ⟨rfl, hnegY0.symm⟩]

/-- **Unconditional characteristic-`2` theorem** (no `a₃ = 0` or `a₄ = 0` assumption):
for every elliptic curve `W` over `𝔽_{2^m}` with `|W.Point| = 2 ^ r * M` (`1 ≤ r`, `¬ 2 ∣ M`),
there is a subgroup `B ≤ W.Point` of order `M` with
`GenJacTwo W ≃+ B × ZMod (2 ^ (r + 1)) × (Fin (m - 1) → ZMod 2)`. -/
theorem char2_genJacTwo_addEquiv [W.IsElliptic] [CharP F 2] [Fintype F] [Fintype W.Point]
    [DecidableEq W.Point] {m r M : ℕ} (hFcard : Fintype.card F = 2 ^ m)
    (hcard : Fintype.card W.Point = 2 ^ r * M) (hr : 1 ≤ r) (hndvd : ¬ 2 ∣ M) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      Nonempty (GenJacTwo W ≃+ B × ZMod (2 ^ (r + 1)) × (Fin (m - 1) → ZMod 2)) := by
  have ha₁ : W.a₁ ≠ 0 := fun ha₁0 =>
    char2_a1_eq_zero_not_two_dvd_card W ha₁0
      (by rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) M)
  obtain ⟨P₀, hP0_ne, h2P0, huniq, h2lift⟩ := char2_two_torsion_of_a1_ne_zero W ha₁
  have huniq' : ∀ P : W.Point, 2 • P = 0 → P ∈ AddSubgroup.zmultiples P₀ := fun P h2P => by
    rcases huniq P h2P with rfl | rfl
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.mem_zmultiples _
  have hlift : (2 • (⟨P₀, 0⟩ : GenJacTwo W)).val ≠ 0 := by
    rw [h2lift]; exact neg_ne_zero.2 ha₁
  exact genJacTwo_addEquiv_of_unique_p_torsion W Nat.prime_two hFcard hcard hndvd
    hP0_ne h2P0 huniq' hlift

/-- **Complete unconditional `J_{2O}(W)` classification across all primes `p`:** for every finite
field `F` of characteristic `p` and order `p ^ m`, and every elliptic curve `W` (`[W.IsElliptic]`)
over `F`:
* if `¬ p ∣ |W.Point|`, then `GenJacTwo W ≃+ W.Point × F` (completely split);
* if `|W.Point| = p ^ r * M` with `1 ≤ r` and `¬ p ∣ M`, then there is `B ≤ W.Point` of order `M`
  with `GenJacTwo W ≃+ B × ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p)` (non-split). -/
theorem all_primes_genJacTwo_addEquiv [W.IsElliptic] {p m r M : ℕ} (hp : p.Prime) [CharP F p]
    [Fintype F] [Fintype W.Point] [DecidableEq W.Point]
    (hFcard : Fintype.card F = p ^ m) (hcard : Fintype.card W.Point = p ^ r * M)
    (hr : 1 ≤ r) (hndvd : ¬ p ∣ M) :
    ∃ B : AddSubgroup W.Point, Nat.card B = M ∧ 1 ≤ r ∧
      Nonempty (GenJacTwo W ≃+ B × ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p)) := by
  by_cases hp2 : p = 2
  · subst hp2; exact char2_genJacTwo_addEquiv W hFcard hcard hr hndvd
  · exact odd_prime_genJacTwo_addEquiv W hp hp2 hFcard hcard hr hndvd

/-- Dichotomy form of `all_primes_genJacTwo_addEquiv`: every elliptic curve over `𝔽_{p^m}` either
splits as `W.Point × F` (`p ∤ |W.Point|`) or forms a non-split `B_M × ℤ/p^(r+1) × (ℤ/p)^(m-1)`
(`p ∣ |W.Point|`). -/
theorem all_primes_genJacTwo_dichotomy [W.IsElliptic] {p m : ℕ} (hp : p.Prime) [CharP F p]
    [Fintype F] [Fintype W.Point] [DecidableEq W.Point] (hFcard : Fintype.card F = p ^ m) :
    (¬ p ∣ Fintype.card W.Point ∧ Nonempty (GenJacTwo W ≃+ W.Point × F)) ∨
    (∃ r M : ℕ, 1 ≤ r ∧ ¬ p ∣ M ∧ Fintype.card W.Point = p ^ r * M ∧
      ∃ B : AddSubgroup W.Point, Nat.card B = M ∧
        Nonempty (GenJacTwo W ≃+ B × ZMod (p ^ (r + 1)) × (Fin (m - 1) → ZMod p))) := by
  by_cases hdvd : p ∣ Fintype.card W.Point
  · right
    have hfactor : ∀ n : ℕ, 0 < n → ∃ r M : ℕ, ¬ p ∣ M ∧ n = p ^ r * M := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro hn
        by_cases hpn : p ∣ n
        · obtain ⟨m, hm⟩ := hpn
          have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
          have hm_lt : m < n := by
            rw [hm]; exact lt_mul_of_one_lt_left hm_pos hp.one_lt
          obtain ⟨r, M, hndvd, hmeq⟩ := ih m hm_lt hm_pos
          exact ⟨r + 1, M, hndvd, by rw [hm, hmeq, pow_succ']; ring⟩
        · exact ⟨0, n, hpn, by simp⟩
    obtain ⟨r, M, hndvd, hM⟩ := hfactor (Fintype.card W.Point) Fintype.card_pos
    have hr : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero, one_mul] at hM
      exact hndvd (hM ▸ hdvd)
    obtain ⟨B, hB, hr', he⟩ := all_primes_genJacTwo_addEquiv W hp hFcard hM hr hndvd
    exact ⟨r, M, hr', hndvd, hM, B, hB, he⟩
  · left
    refine ⟨hdvd, ⟨GenJacTwo.addEquivProd fun h0 =>
      hdvd ((CharP.cast_eq_zero_iff F p _).1 h0)⟩⟩

end AllCharDichotomy

/-! ## Helpers for counting points on concrete affine Weierstrass curves -/

def pointEquivOption {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
    (hns : ∀ x y : F, W.Equation x y → W.Nonsingular x y) :
    W.Point ≃ Option {p : F × F // W.Equation p.1 p.2} where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), h.left⟩
  invFun o := match o with
    | none => .zero
    | some ⟨(x, y), h⟩ => .some x y (hns x y h)
  left_inv P := by cases P <;> rfl
  right_inv o := by cases o with | none => rfl | some p => rfl

private lemma card_point_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [Fintype W.Point]
    (hns : ∀ x y : F, W.Equation x y → W.Nonsingular x y)
    (P : F → F → Prop) [∀ x, DecidablePred (P x)]
    (hP : ∀ x y : F, W.Equation x y ↔ P x y) :
    Fintype.card W.Point =
      1 + ∑ x : F, #{y : F | P x y} := by
  classical
  have e' : W.Point ≃ Option {p : F × F // P p.1 p.2} :=
    (pointEquivOption W hns).trans (Equiv.optionCongr (Equiv.subtypeEquivRight fun p => hP p.1 p.2))
  rw [Fintype.card_congr e', Fintype.card_option, add_comm]
  congr 1
  have hsub : Fintype.card {p : F × F // P p.1 p.2} =
      #{p : F × F | P p.1 p.2} := Fintype.card_subtype _
  rw [hsub, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

private lemma trivial_prod_equiv {B A C : Type*} [AddCommGroup B] [AddCommGroup A]
    [AddCommGroup C] [Finite B] (hB : Nat.card B = 1) (eC : C ≃+ Unit) :
    Nonempty (B × A × C ≃+ A) := by
  have : Subsingleton B := (Nat.card_eq_one_iff_unique.1 hB).1
  refine ⟨{
    toFun := fun x => x.2.1
    invFun := fun a => (0, a, 0)
    left_inv := fun ⟨b, a, c⟩ => by
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl ?_)
      exact eC.injective (Subsingleton.elim _ _)
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }⟩

private def finZeroFunAddEquiv (A : Type*) [AddCommGroup A] : (Fin 0 → A) ≃+ Unit where
  toFun := fun _ => ()
  invFun := fun _ => Fin.elim0
  left_inv := fun _ => funext fun i => i.elim0
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

/-! ## Witness 1: `y² = x³ + 3 x + 2` over `𝔽₅` → `ℤ / 25` -/

section CurveF5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The elliptic curve `y² = x³ + 3 x + 2` over `𝔽₅` (`Δ = 4 ≠ 0`, `|E(𝔽₅)| = 5`). -/
def curveF5 : WeierstrassCurve.Affine (ZMod 5) := ⟨0, 0, 0, 3, 2⟩

instance : curveF5.IsElliptic := ⟨isUnit_iff_ne_zero.2 (by decide)⟩

noncomputable instance : Fintype curveF5.Point := by
  classical
  exact Fintype.ofEquiv _ (pointEquivOption curveF5 (fun _ _ h =>
    short_nonsingular_of_equation curveF5 (p := 5) (by decide) (by decide) (by decide)
      rfl rfl rfl h)).symm

lemma card_curveF5_point : Fintype.card curveF5.Point = 5 := by
  rw [card_point_eq_sum curveF5 (fun _ _ h =>
    short_nonsingular_of_equation curveF5 (p := 5) (by decide) (by decide) (by decide)
      rfl rfl rfl h) (fun x y => y ^ 2 = x ^ 3 + 3 * x + 2)
    (fun x y => by simp [curveF5, WeierstrassCurve.Affine.equation_iff])]
  decide

/-- **`GenJacTwo curveF5 ≃+ ZMod 25`** (non-split `5`-extension over `𝔽₅`). -/
theorem curveF5_genJacTwo_addEquiv :
    Nonempty (GenJacTwo curveF5 ≃+ ZMod 25) := by
  classical
  obtain ⟨B, hB, -, ⟨e⟩⟩ := odd_prime_genJacTwo_addEquiv curveF5 (p := 5) (m := 1) (r := 1) (M := 1)
    (by decide) (by decide) (by simp) (by rw [card_curveF5_point]; norm_num)
    (by omega) (by norm_num)
  obtain ⟨e'⟩ := trivial_prod_equiv (A := ZMod 25) hB (finZeroFunAddEquiv (ZMod 5))
  exact ⟨e.trans e'⟩

/-- Concrete Babai–Sós Sidon set in `ZMod 25` coming from `J_{2O}(curveF5)`. -/
theorem exists_isBabaiSosSidon_curveF5 :
    ∃ S : Finset (ZMod 25), S.IsBabaiSosSidon ∧ 4 ≤ 2 * #S := by
  classical
  obtain ⟨e⟩ := curveF5_genJacTwo_addEquiv
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_genJacTwo curveF5
  refine ⟨S.image e, hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective S e.injective]
  rw [card_curveF5_point] at hcard
  exact hcard

end CurveF5

/-! ## Witness 2: Koblitz `E₀ : y² + x y = x³ + 1` over `𝔽₁₆` → `ℤ / 32 × (ℤ / 2)³` -/

section Koblitz16

open TwistedProd

def f16Inv (x : F16) : F16 :=
  f16Mul (f16P8 x) (f16Mul (f16P4 x) (f16Sq x))

lemma f16Mul_one : ∀ x : F16, f16Mul x ⟨true, false, false, false⟩ = x := by decide
lemma f16One_mul : ∀ x : F16, f16Mul ⟨true, false, false, false⟩ x = x := by decide
lemma f16Mul_comm' : ∀ u v : F16, f16Mul u v = f16Mul v u := by decide
lemma f16Mul_zero : ∀ x : F16, f16Mul x f16Zero = f16Zero := by decide
lemma f16Zero_mul : ∀ x : F16, f16Mul f16Zero x = f16Zero := by decide

lemma f16Mul_add_r : ∀ u v₁ v₂ : F16,
    f16Mul u (f16Add v₁ v₂) = f16Add (f16Mul u v₁) (f16Mul u v₂) := fun u v₁ v₂ => by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  ext <;> simp only [f16Mul, f16Add, Bool.and_xor_distrib_left] <;> ac_rfl

lemma f16Mul_add_l : ∀ u₁ u₂ v : F16,
    f16Mul (f16Add u₁ u₂) v = f16Add (f16Mul u₁ v) (f16Mul u₂ v) := fun u₁ u₂ v => by
  rw [f16Mul_comm', f16Mul_add_r, f16Mul_comm' v u₁, f16Mul_comm' v u₂]

private def f16Basis (i : Fin 4) : F16 :=
  match i with
  | 0 => ⟨true, false, false, false⟩
  | 1 => ⟨false, true, false, false⟩
  | 2 => ⟨false, false, true, false⟩
  | 3 => ⟨false, false, false, true⟩

private lemma f16_decomp (x : F16) :
    x = f16Add (f16Add (if x.a0 then f16Basis 0 else f16Zero)
                       (if x.a1 then f16Basis 1 else f16Zero))
               (f16Add (if x.a2 then f16Basis 2 else f16Zero)
                       (if x.a3 then f16Basis 3 else f16Zero)) := by
  cases x; case mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma f16Mul_assoc_basis : ∀ i j k : Fin 4,
    f16Mul (f16Mul (f16Basis i) (f16Basis j)) (f16Basis k) =
      f16Mul (f16Basis i) (f16Mul (f16Basis j) (f16Basis k)) := by decide

lemma f16Mul_assoc' : ∀ u v w : F16,
    f16Mul (f16Mul u v) w = f16Mul u (f16Mul v w) := by
  intro u v w
  have step_w : ∀ a b : F16,
      (∀ k : Fin 4, f16Mul (f16Mul a b) (f16Basis k) = f16Mul a (f16Mul b (f16Basis k))) →
      f16Mul (f16Mul a b) w = f16Mul a (f16Mul b w) := by
    intro a b h
    rw [f16_decomp w]
    simp only [f16Mul_add_r]
    congr 1 <;> congr 1 <;> split_ifs <;> simp [f16Mul_zero, h]
  refine step_w u v fun k => ?_
  have step_v : ∀ a : F16,
      (∀ j : Fin 4, f16Mul (f16Mul a (f16Basis j)) (f16Basis k) =
        f16Mul a (f16Mul (f16Basis j) (f16Basis k))) →
      f16Mul (f16Mul a v) (f16Basis k) = f16Mul a (f16Mul v (f16Basis k)) := by
    intro a h
    rw [f16_decomp v]
    simp only [f16Mul_add_r, f16Mul_add_l]
    congr 1 <;> congr 1 <;> split_ifs <;> simp [f16Mul_zero, f16Zero_mul, h]
  refine step_v u fun j => ?_
  rw [f16_decomp u]
  simp only [f16Mul_add_l]
  congr 1 <;> congr 1 <;> split_ifs <;> simp [f16Zero_mul, f16Mul_assoc_basis]

lemma f16Mul_inv : ∀ x : F16, x ≠ f16Zero →
    f16Mul x (f16Inv x) = ⟨true, false, false, false⟩ := by decide

lemma f16Inv_zero : f16Inv f16Zero = f16Zero := by decide

/-- Field structure on `TwistedProd.F16 = 𝔽₂[t] / (t⁴ + t + 1)`. -/
instance : Field F16 where
  one := ⟨true, false, false, false⟩
  mul := f16Mul
  inv := f16Inv
  zero_mul := f16Zero_mul
  mul_zero := f16Mul_zero
  one_mul := f16One_mul
  mul_one := f16Mul_one
  mul_comm := f16Mul_comm'
  mul_assoc := f16Mul_assoc'
  left_distrib := f16Mul_add_r
  right_distrib := f16Mul_add_l
  exists_pair_ne := ⟨f16Zero, ⟨true, false, false, false⟩, by decide⟩
  mul_inv_cancel := f16Mul_inv
  inv_zero := f16Inv_zero
  nnqsmul := _
  qsmul := _

instance : CharP F16 2 where
  cast_eq_zero_iff n := by
    have h2 : (2 : F16) = 0 := by decide
    have h2c : ((2 : ℕ) : F16) = 0 := by simpa using h2
    constructor
    · intro h
      by_contra hndvd
      have hmod : n % 2 = 1 := by omega
      have : (n : F16) = 1 := by
        rw [← Nat.div_add_mod n 2, Nat.cast_add, Nat.cast_mul, h2c, zero_mul, zero_add, hmod]
        simp
      rw [this] at h
      exact one_ne_zero h
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, h2c, zero_mul]

/-- The Koblitz elliptic curve `E₀ : y² + x y = x³ + 1` over `𝔽₁₆`. -/
def curveKoblitz16 : WeierstrassCurve.Affine F16 := ⟨1, 0, 0, 0, 1⟩

instance : curveKoblitz16.IsElliptic := ⟨isUnit_iff_ne_zero.2 (by decide)⟩

noncomputable instance : Fintype curveKoblitz16.Point := by
  classical
  exact Fintype.ofEquiv _ (pointEquivOption curveKoblitz16
    (fun _ _ h => char2_nonsingular_of_equation curveKoblitz16 h)).symm

lemma card_curveKoblitz16_point : Fintype.card curveKoblitz16.Point = 16 := by
  rw [card_point_eq_sum curveKoblitz16
    (fun _ _ h => char2_nonsingular_of_equation curveKoblitz16 h)
    (fun x y => y ^ 2 + x * y = x ^ 3 + 1)
    (fun x y => by simp [curveKoblitz16, WeierstrassCurve.Affine.equation_iff])]
  decide

/-- **`GenJacTwo curveKoblitz16 ≃+ ZMod 32 × (Fin 3 → ZMod 2)`** (non-split `2`-extension of
order `512` over `𝔽₁₆`). -/
theorem curveKoblitz16_genJacTwo_addEquiv :
    Nonempty (GenJacTwo curveKoblitz16 ≃+ ZMod 32 × (Fin 3 → ZMod 2)) := by
  classical
  have hFcard : Fintype.card F16 = 2 ^ 4 := by
    rw [Fintype.card_congr f16Equiv]; decide
  obtain ⟨B, hB, -, ⟨e⟩⟩ := char2_ordinary_genJacTwo_addEquiv curveKoblitz16
    (m := 4) (r := 4) (M := 1) hFcard one_ne_zero rfl rfl one_ne_zero
    (by rw [card_curveKoblitz16_point]; norm_num) (by decide)
  have : Subsingleton B := (Nat.card_eq_one_iff_unique.1 hB).1
  refine ⟨e.trans {
    toFun := fun x => x.2
    invFun := fun a => (0, a)
    left_inv := fun ⟨b, a⟩ => Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }⟩

/-- Concrete Babai–Sós Sidon set of size `≥ 8` (`15 ≤ 2 · |S|`) in `ZMod 32 × (Fin 3 → ZMod 2)`
coming from `J_{2O}(curveKoblitz16)`. -/
theorem exists_isBabaiSosSidon_curveKoblitz16 :
    ∃ S : Finset (ZMod 32 × (Fin 3 → ZMod 2)), S.IsBabaiSosSidon ∧ 15 ≤ 2 * #S := by
  obtain ⟨e⟩ := curveKoblitz16_genJacTwo_addEquiv
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_genJacTwo curveKoblitz16
  refine ⟨S.image e, hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective S e.injective]
  rw [card_curveKoblitz16_point] at hcard
  exact hcard

end Koblitz16

/-! ## Witness 3: `y² = x³ + 2 x + t` over `𝔽₂₅ = 𝔽₅[t] / (t² - 3)` → `ℤ / 125 × ℤ / 5` -/

section CurveF25

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The finite field `𝔽₂₅ = 𝔽₅[t] / (t² - 3)` (`t² = -2 = 3 mod 5`). -/
@[ext]
structure F25 where
  a : ZMod 5
  b : ZMod 5
deriving DecidableEq

def f25Equiv : F25 ≃ ZMod 5 × ZMod 5 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype F25 := Fintype.ofEquiv _ f25Equiv.symm

def f25Add (x y : F25) : F25 := ⟨x.a + y.a, x.b + y.b⟩
def f25Neg (x : F25) : F25 := ⟨-x.a, -x.b⟩
def f25Mul (x y : F25) : F25 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def f25Norm (x : F25) : ZMod 5 := x.a ^ 2 - 3 * x.b ^ 2
def f25Inv (x : F25) : F25 := ⟨x.a / f25Norm x, -x.b / f25Norm x⟩

instance : Zero F25 := ⟨⟨0, 0⟩⟩
instance : One F25 := ⟨⟨1, 0⟩⟩
instance : Add F25 := ⟨f25Add⟩
instance : Neg F25 := ⟨f25Neg⟩
instance : Mul F25 := ⟨f25Mul⟩
instance : Inv F25 := ⟨f25Inv⟩

private lemma f25Norm_ne_zero : ∀ x : F25, x ≠ 0 → f25Norm x ≠ 0 := by decide

instance : Field F25 where
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  add_comm x y := by ext <;> exact add_comm _ _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_mul x := by
    ext
    · change (0 : ZMod 5) * x.a + 3 * 0 * x.b = 0; ring
    · change (0 : ZMod 5) * x.b + 0 * x.a = 0; ring
  mul_zero x := by
    ext
    · change x.a * (0 : ZMod 5) + 3 * x.b * 0 = 0; ring
    · change x.a * (0 : ZMod 5) + x.b * 0 = 0; ring
  one_mul x := by
    ext
    · change (1 : ZMod 5) * x.a + 3 * 0 * x.b = x.a; ring
    · change (1 : ZMod 5) * x.b + 0 * x.a = x.b; ring
  mul_one x := by
    ext
    · change x.a * (1 : ZMod 5) + 3 * x.b * 0 = x.a; ring
    · change x.a * (0 : ZMod 5) + x.b * 1 = x.b; ring
  mul_comm x y := by
    ext
    · change x.a * y.a + 3 * x.b * y.b = y.a * x.a + 3 * y.b * x.b; ring
    · change x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a; ring
  mul_assoc x y z := by
    ext
    · change (x.a * y.a + 3 * x.b * y.b) * z.a + 3 * (x.a * y.b + x.b * y.a) * z.b =
        x.a * (y.a * z.a + 3 * y.b * z.b) + 3 * x.b * (y.a * z.b + y.b * z.a); ring
    · change (x.a * y.a + 3 * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a) * z.a =
        x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + 3 * y.b * z.b); ring
  left_distrib x y z := by
    ext
    · change x.a * (y.a + z.a) + 3 * x.b * (y.b + z.b) =
        (x.a * y.a + 3 * x.b * y.b) + (x.a * z.a + 3 * x.b * z.b); ring
    · change x.a * (y.b + z.b) + x.b * (y.a + z.a) =
        (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a); ring
  right_distrib x y z := by
    ext
    · change (x.a + y.a) * z.a + 3 * (x.b + y.b) * z.b =
        (x.a * z.a + 3 * x.b * z.b) + (y.a * z.a + 3 * y.b * z.b); ring
    · change (x.a + y.a) * z.b + (x.b + y.b) * z.a =
        (x.a * z.b + x.b * z.a) + (y.a * z.b + y.b * z.a); ring
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel x hx := by
    have hn : f25Norm x ≠ 0 := f25Norm_ne_zero x hx
    ext
    · change x.a * (x.a / f25Norm x) + 3 * x.b * (-x.b / f25Norm x) = 1
      have : x.a * (x.a / f25Norm x) + 3 * x.b * (-x.b / f25Norm x) =
          (x.a ^ 2 - 3 * x.b ^ 2) / f25Norm x := by field_simp [hn]; ring
      rw [this]; exact div_self hn
    · change x.a * (-x.b / f25Norm x) + x.b * (x.a / f25Norm x) = 0
      field_simp [hn]; ring
  inv_zero := by
    ext
    · change (0 : ZMod 5) / f25Norm 0 = 0; simp
    · change -(0 : ZMod 5) / f25Norm 0 = 0; simp
  nnqsmul := _
  qsmul := _

private lemma f25_natCast (n : ℕ) : (n : F25) = ⟨(n : ZMod 5), 0⟩ := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih, Nat.cast_succ]
    ext
    · change (n : ZMod 5) + 1 = (n : ZMod 5) + 1; rfl
    · change (0 : ZMod 5) + 0 = 0; ring

instance : CharP F25 5 where
  cast_eq_zero_iff n := by
    rw [f25_natCast]
    constructor
    · intro h
      have ha : (n : ZMod 5) = 0 := by
        have := congrArg F25.a h
        simpa [show (0 : F25) = ⟨0, 0⟩ from rfl] using this
      exact (ZMod.natCast_eq_zero_iff n 5).1 ha
    · intro hdvd
      have ha : (n : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff n 5).2 hdvd
      ext
      · change (n : ZMod 5) = 0; exact ha
      · change (0 : ZMod 5) = 0; rfl

/-- The elliptic curve `y² = x³ + 2 x + t` over `𝔽₂₅ = 𝔽₅[t] / (t² - 3)`. -/
def curveF25 : WeierstrassCurve.Affine F25 := ⟨0, 0, 0, ⟨2, 0⟩, ⟨0, 1⟩⟩

private lemma f25_pow_eq (x : F25) : x ^ 2 = f25Mul x x := by rw [sq]; rfl
private lemma f25_cube_eq (x : F25) : x ^ 3 = f25Mul (f25Mul x x) x := by
  rw [pow_succ, f25_pow_eq]; rfl

instance : curveF25.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 ?_⟩
  have hΔ : curveF25.Δ = ⟨2, 0⟩ := by
    have h4 : (4 : F25) = ⟨4, 0⟩ := by simpa using f25_natCast 4
    have h8 : (8 : F25) = ⟨3, 0⟩ := by
      have h := f25_natCast 8
      change (8 : F25) = ⟨((8 : ℕ) : ZMod 5), 0⟩ at h
      rw [h]; ext <;> decide
    have h9 : (9 : F25) = ⟨4, 0⟩ := by
      have h := f25_natCast 9
      change (9 : F25) = ⟨((9 : ℕ) : ZMod 5), 0⟩ at h
      rw [h]; ext <;> decide
    have h27 : (27 : F25) = ⟨2, 0⟩ := by
      have h := f25_natCast 27
      change (27 : F25) = ⟨((27 : ℕ) : ZMod 5), 0⟩ at h
      rw [h]; ext <;> decide
    have h2 : (2 : F25) = ⟨2, 0⟩ := by simpa using f25_natCast 2
    have h0 : (0 : F25) = ⟨0, 0⟩ := rfl
    have hb2 : curveF25.b₂ = ⟨0, 0⟩ := by
      rw [b₂, curveF25, h4]; exact rfl
    have hb4 : curveF25.b₄ = ⟨4, 0⟩ := by
      rw [b₄, curveF25, h2]
      change f25Add (f25Mul ⟨2, 0⟩ ⟨2, 0⟩) (f25Mul ⟨0, 0⟩ ⟨0, 0⟩) = ⟨4, 0⟩; decide
    have hb6 : curveF25.b₆ = ⟨0, 4⟩ := by
      rw [b₆, curveF25, h4]
      change f25Add (f25Mul ⟨0, 0⟩ ⟨0, 0⟩) (f25Mul ⟨4, 0⟩ ⟨0, 1⟩) = ⟨0, 4⟩; decide
    rw [Δ, hb2, hb4, hb6, h8, h9, h27]
    simp only [show (⟨0, 0⟩ : F25) = 0 from rfl, zero_pow (by norm_num : 2 ≠ 0),
      neg_zero, zero_mul]
    change f25Add (f25Neg (f25Mul ⟨3, 0⟩ (f25Mul (f25Mul ⟨4, 0⟩ ⟨4, 0⟩) ⟨4, 0⟩)))
      (f25Neg (f25Mul ⟨2, 0⟩ (f25Mul ⟨0, 4⟩ ⟨0, 4⟩))) = ⟨2, 0⟩
    decide
  rw [hΔ]; decide

noncomputable instance : Fintype curveF25.Point := by
  classical
  exact Fintype.ofEquiv _ (pointEquivOption curveF25 (fun _ _ h =>
    short_nonsingular_of_equation curveF25 (p := 5) (by decide) (by decide) (by decide)
      rfl rfl rfl h)).symm

lemma card_curveF25_point : Fintype.card curveF25.Point = 25 := by
  rw [card_point_eq_sum curveF25 (fun _ _ h =>
    short_nonsingular_of_equation curveF25 (p := 5) (by decide) (by decide) (by decide)
      rfl rfl rfl h) (fun x y => f25Mul y y = f25Add (f25Add (f25Mul (f25Mul x x) x) (f25Mul ⟨2, 0⟩ x)) ⟨0, 1⟩)
    (fun x y => by
      simp only [curveF25, WeierstrassCurve.Affine.equation_iff, zero_mul, add_zero, f25_pow_eq,
        f25_cube_eq]
      rfl)]
  decide

/-- **`GenJacTwo curveF25 ≃+ ZMod 125 × ZMod 5`** (a mixed-exponent non-split group of order `625`
coming from `odd_prime_genJacTwo_addEquiv` over `𝔽₂₅`). -/
theorem curveF25_genJacTwo_addEquiv :
    Nonempty (GenJacTwo curveF25 ≃+ ZMod 125 × ZMod 5) := by
  classical
  have hFcard : Fintype.card F25 = 5 ^ 2 := by
    rw [Fintype.card_congr f25Equiv]; decide
  obtain ⟨B, hB, -, ⟨e⟩⟩ := odd_prime_genJacTwo_addEquiv curveF25 (p := 5) (m := 2) (r := 2) (M := 1)
    (by decide) (by decide) hFcard (by rw [card_curveF25_point]; norm_num)
    (by omega) (by norm_num)
  have : Subsingleton B := (Nat.card_eq_one_iff_unique.1 hB).1
  let e1 : (Fin 1 → ZMod 5) ≃+ ZMod 5 :=
    { toFun := fun f => f 0
      invFun := fun a _ => a
      left_inv := fun f => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨e.trans {
    toFun := fun x => (x.2.1, e1 x.2.2)
    invFun := fun p => (0, p.1, e1.symm p.2)
    left_inv := fun ⟨b, a, c⟩ => Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (e1.symm_apply_apply c))
    right_inv := fun ⟨a, c⟩ => Prod.ext rfl (e1.apply_symm_apply c)
    map_add' := fun _ _ => rfl }⟩

/-- Concrete Babai–Sós Sidon set of size `≥ 12` (`24 ≤ 2 · |S|`) in `ZMod 125 × ZMod 5`
coming from `J_{2O}(curveF25)`. -/
theorem exists_isBabaiSosSidon_curveF25 :
    ∃ S : Finset (ZMod 125 × ZMod 5), S.IsBabaiSosSidon ∧ 24 ≤ 2 * #S := by
  obtain ⟨e⟩ := curveF25_genJacTwo_addEquiv
  obtain ⟨S, hS, hcard⟩ := exists_isBabaiSosSidon_genJacTwo curveF25
  refine ⟨S.image e, hS.image_of_injective e e.injective, ?_⟩
  rw [card_image_of_injective S e.injective]
  rw [card_curveF25_point] at hcard
  exact hcard

end CurveF25

end WeierstrassCurve.Affine
