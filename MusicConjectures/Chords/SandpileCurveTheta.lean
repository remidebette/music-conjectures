module

public import MusicConjectures.Chords.SandpileCurveFree

/-!
# H₂: the map `Θ` from `Q_L(N)/3^J` to the graph side

Row G4 of `notes/problems/sandpile-h2-lean.md`, the curve's half. By G3
(`SandpileCurveFree.lean`), modulo `3^J N + xN`, `x = h^(3^k) − 1`, an element of the line `N`
is `A(h) e₁ + B(h) e₂` for polynomials `A, B` over `ℤ`, unique up to `3^J` and `X^(3^k) − 1`.
So for a group `Gr` killed by `3^J`, with an action `τ` of `ℤ²` in which `T = τ(0, 1)` has
`T^(3^k) = 1`, and two elements `δ₁, δ₂`, `Θ(A(h) e₁ + B(h) e₂) = A(T) δ₁ + B(T) δ₂` is a
well defined additive map on `N` (`theta`), with `Θ(h y) = T Θ(y)` (`thetaFun_h_mul`).

When `g` acts on `δ₁, δ₂` by the relations it satisfies on `e₁, e₂`, written for `(1 + h) g e_i`
on the basis, `Θ(g y) = S Θ(y)` with `S = τ(1, 0)` (`thetaFun_g_mul`): `1 + T` is injective on
`Gr`, as `3^k` is odd and `2` is a unit modulo `3^J` (`one_add_injective`). Then
`Θ(g^φ y) = τ(φ) Θ(y)` for every `φ ∈ ℤ²` (`thetaFun_gpow_mul`); and when `τ` is trivial on `L`,
`Θ` kills `I_L N`, so it passes to `Q_L(N)/3^J` (`exists_thetaQ`). The graph side gives `Gr` and
`τ` (`SandpileCurveGraphs.lean`).

Ours (elementary).
-/

@[expose] public section

open PowerSeries AddCommGroup

namespace Sandpile

namespace CurveRing

/-! ### Multiplying the lines -/

theorem mul_mem_lineSub {n₀ c w : CurveRing} (hc : c ∈ lineSub 1) (hw : w ∈ lineSub n₀) :
    c * w ∈ lineSub n₀ := by
  obtain ⟨l, t, rfl⟩ := exists_eq_of_mem_lineSub hc
  obtain ⟨l', s, rfl⟩ := exists_eq_of_mem_lineSub hw
  have := const_mul_add_mem_lineSub n₀ (l * l')
    (mk (const l) * s + t * (mk (const l') * n₀ + z * s))
  convert this using 1
  rw [← constHom_apply, ← constHom_apply, ← constHom_apply, map_mul]; ring

theorem one_mem_lineSub_one : (1 : CurveRing) ∈ lineSub 1 :=
  mem_lineSub_of_sub_mem (by simp)

theorem h_mem_lineSub_one : (hUnit : CurveRing) ∈ lineSub 1 :=
  mem_lineSub_of_sub_mem (by
    have : (hUnit : CurveRing) - 1 = z * 1 := by rw [z, mul_one]
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

theorem gpow_mem_lineSub_one (φ : ℤ × ℤ) : (gpow φ : CurveRing) ∈ lineSub 1 :=
  mem_lineSub_of_sub_mem (by rw [← z_mul_xp]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

theorem aeval_h_mem_lineSub_one (A : Polynomial ℤ) :
    Polynomial.aeval (hUnit : CurveRing) A ∈ lineSub 1 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, eq_intCast, ← zsmul_one, smul_mul_assoc, one_mul]
    refine zsmul_mem ?_ _
    induction n with
    | zero => rw [pow_zero]; exact one_mem_lineSub_one
    | succ n ih => rw [pow_succ']; exact mul_mem_lineSub h_mem_lineSub_one ih

/-! ### `3^J (·) + x N` -/

/-- The elements `3^J a + x w`, `a ∈ 𝔹`, `w ∈ N`. -/
def modSub (n₀ : CurveRing) (k J : ℕ) : AddSubgroup CurveRing where
  carrier := {y | ∃ a : CurveRing, ∃ w ∈ lineSub n₀, y = 3 ^ J * a + hx k * w}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, w, hw, rfl⟩ ⟨a', w', hw', rfl⟩
    exact ⟨a + a', w + w', add_mem hw hw', by ring⟩
  neg_mem' := by
    rintro _ ⟨a, w, hw, rfl⟩
    exact ⟨-a, -w, neg_mem hw, by ring⟩

theorem mul_mem_modSub {n₀ c y : CurveRing} {k J : ℕ} (hc : c ∈ lineSub 1)
    (hy : y ∈ modSub n₀ k J) : c * y ∈ modSub n₀ k J := by
  obtain ⟨a, w, hw, rfl⟩ := hy
  exact ⟨c * a, c * w, mul_mem_lineSub hc hw, by ring⟩

/-! ### Polynomials in `h` -/

/-- `A(h) e₁ + B(h) e₂`. -/
noncomputable def combP (e₁ e₂ : CurveRing) (A B : Polynomial ℤ) : CurveRing :=
  Polynomial.aeval (hUnit : CurveRing) A * e₁ + Polynomial.aeval (hUnit : CurveRing) B * e₂

theorem combP_mem {n₀ e₁ e₂ : CurveRing} (he₁ : e₁ ∈ lineSub n₀) (he₂ : e₂ ∈ lineSub n₀)
    (A B : Polynomial ℤ) : combP e₁ e₂ A B ∈ lineSub n₀ :=
  add_mem (mul_mem_lineSub (aeval_h_mem_lineSub_one A) he₁)
    (mul_mem_lineSub (aeval_h_mem_lineSub_one B) he₂)

theorem combP_sub (e₁ e₂ : CurveRing) (A B A' B' : Polynomial ℤ) :
    combP e₁ e₂ (A - A') (B - B') = combP e₁ e₂ A B - combP e₁ e₂ A' B' := by
  simp only [combP, map_sub]; ring

/-- The polynomial with coefficients `α`. -/
noncomputable def polyZ {n : ℕ} (α : Fin n → ℤ) : Polynomial ℤ :=
  ∑ i, Polynomial.C (α i) * Polynomial.X ^ (i : ℕ)

theorem combHom_eq_combP (k : ℕ) (e₁ e₂ : CurveRing)
    (αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)) :
    combHom k e₁ e₂ αβ = combP e₁ e₂ (polyZ αβ.1) (polyZ αβ.2) := by
  simp only [combHom_apply, combP, polyZ, map_sum, map_mul, map_pow, Polynomial.aeval_X,
    Finset.sum_mul, ← Finset.sum_add_distrib, Polynomial.aeval_C]
  simp only [eq_intCast]

theorem combP_eq_combHom {k : ℕ} (e₁ e₂ : CurveRing) {A B : Polynomial ℤ}
    (hA : A.natDegree < 3 ^ k) (hB : B.natDegree < 3 ^ k) :
    combP e₁ e₂ A B = combHom k e₁ e₂ (fun i => A.coeff i, fun i => B.coeff i) := by
  rw [combHom_apply, combP, Polynomial.aeval_eq_sum_range' hA,
    Polynomial.aeval_eq_sum_range' hB, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_range]
  simp only [Algebra.smul_def, eq_intCast, mul_assoc]

theorem monic_X_pow_sub_one (k : ℕ) :
    (Polynomial.X ^ 3 ^ k - Polynomial.C 1 : Polynomial ℤ).Monic :=
  Polynomial.monic_X_pow_sub_C (1 : ℤ) (by positivity)

theorem aeval_X_pow_sub_one (k : ℕ) :
    Polynomial.aeval (hUnit : CurveRing) (Polynomial.X ^ 3 ^ k - Polynomial.C 1 : Polynomial ℤ) =
      hx k := by
  simp [hx]


/-! ### The map `Θ` to a group with an action of `h` and `g` -/

section Theta

open Polynomial

variable {Gr : Type*} [AddCommGroup Gr]

theorem end_mul_apply (f g : AddMonoid.End Gr) (x : Gr) : (f * g) x = f (g x) := rfl

theorem end_add_apply (f g : AddMonoid.End Gr) (x : Gr) : (f + g) x = f x + g x := rfl

theorem end_sub_apply (f g : AddMonoid.End Gr) (x : Gr) : (f - g) x = f x - g x := rfl

theorem end_one_apply (x : Gr) : (1 : AddMonoid.End Gr) x = x := rfl

theorem commute_aeval {T S : AddMonoid.End Gr} (h : Commute T S) (A : Polynomial ℤ) :
    Commute (aeval T A) S := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (show Commute _ S from Algebra.commutes a S).mul_left (h.pow_left n)

/-- `A(T) δ₁ + B(T) δ₂`. -/
noncomputable def thetaP (T : AddMonoid.End Gr) (δ₁ δ₂ : Gr) (A B : Polynomial ℤ) : Gr :=
  aeval T A δ₁ + aeval T B δ₂

theorem thetaP_sub (T : AddMonoid.End Gr) (δ₁ δ₂ : Gr) (A B A' B' : Polynomial ℤ) :
    thetaP T δ₁ δ₂ (A - A') (B - B') = thetaP T δ₁ δ₂ A B - thetaP T δ₁ δ₂ A' B' := by
  simp only [thetaP, map_sub, end_sub_apply]; abel

theorem thetaP_add (T : AddMonoid.End Gr) (δ₁ δ₂ : Gr) (A B A' B' : Polynomial ℤ) :
    thetaP T δ₁ δ₂ (A + A') (B + B') = thetaP T δ₁ δ₂ A B + thetaP T δ₁ δ₂ A' B' := by
  simp only [thetaP, map_add, end_add_apply]; abel

theorem thetaP_X_mul (T : AddMonoid.End Gr) (δ₁ δ₂ : Gr) (A B : Polynomial ℤ) :
    thetaP T δ₁ δ₂ (Polynomial.X * A) (Polynomial.X * B) = T (thetaP T δ₁ δ₂ A B) := by
  simp only [thetaP, map_mul, aeval_X, end_mul_apply, map_add]

theorem thetaP_mul (T : AddMonoid.End Gr) (δ₁ δ₂ : Gr) (A B A₁ B₁ A₂ B₂ : Polynomial ℤ) :
    thetaP T δ₁ δ₂ (A * A₁ + B * A₂) (A * B₁ + B * B₂) =
      aeval T A (thetaP T δ₁ δ₂ A₁ B₁) + aeval T B (thetaP T δ₁ δ₂ A₂ B₂) := by
  simp only [thetaP, map_add, map_mul, end_add_apply, end_mul_apply]; abel

variable {n₀ e₁ e₂ : CurveRing} {k J : ℕ}

/-- **What `3^J N + xN` contains has coordinates `0` in a group killed by `3^J` where
`T^(3^k) = 1`**, by the independence of G3. -/
theorem thetaP_eq_zero (he₁ : e₁ ∈ lineSub n₀) (he₂ : e₂ ∈ lineSub n₀)
    (hdvd : ∀ (αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)) (a b : CurveRing), b ∈ lineSub n₀ →
      combHom k e₁ e₂ αβ = 3 ^ J * a + hx k * b → ∀ i, (3 ^ J : ℤ) ∣ αβ.1 i ∧ (3 ^ J : ℤ) ∣ αβ.2 i)
    {T : AddMonoid.End Gr} (hT : T ^ 3 ^ k = 1) (hq : ∀ x : Gr, (3 ^ J : ℤ) • x = 0)
    (δ₁ δ₂ : Gr) {A B : Polynomial ℤ} (h : combP e₁ e₂ A B ∈ modSub n₀ k J) :
    thetaP T δ₁ δ₂ A B = 0 := by
  set F : Polynomial ℤ := Polynomial.X ^ 3 ^ k - Polynomial.C 1 with hF
  have hFm : F.Monic := monic_X_pow_sub_one k
  have hF1 : F ≠ 1 := by
    intro h1
    have := congrArg natDegree h1
    rw [hF, natDegree_X_pow_sub_C, natDegree_one] at this
    exact absurd this (by positivity)
  have hRA : (A %ₘ F).natDegree < 3 ^ k := by
    have := natDegree_modByMonic_lt A hFm hF1
    rwa [hF, natDegree_X_pow_sub_C] at this
  have hRB : (B %ₘ F).natDegree < 3 ^ k := by
    have := natDegree_modByMonic_lt B hFm hF1
    rwa [hF, natDegree_X_pow_sub_C] at this
  obtain ⟨QA, hA⟩ : ∃ Q, A %ₘ F + F * Q = A := ⟨_, modByMonic_add_div A F⟩
  obtain ⟨QB, hB⟩ : ∃ Q, B %ₘ F + F * Q = B := ⟨_, modByMonic_add_div B F⟩
  generalize A %ₘ F = RA at hA hRA
  generalize B %ₘ F = RB at hB hRB
  subst hA hB
  -- the remainders: `combP RA RB ∈ 3^J N + xN`
  have hw : aeval (hUnit : CurveRing) QA * e₁ + aeval (hUnit : CurveRing) QB * e₂ ∈
      lineSub n₀ := combP_mem he₁ he₂ _ _
  have hR : combP e₁ e₂ RA RB ∈ modSub n₀ k J := by
    have : combP e₁ e₂ RA RB = combP e₁ e₂ (RA + F * QA) (RB + F * QB) -
        hx k * (aeval (hUnit : CurveRing) QA * e₁ + aeval (hUnit : CurveRing) QB * e₂) := by
      simp only [combP, map_add, map_mul, hF, aeval_X_pow_sub_one]; ring
    rw [this]
    exact sub_mem h ⟨0, _, hw, by ring⟩
  obtain ⟨a, b, hb, hab⟩ := hR
  rw [combP_eq_combHom e₁ e₂ hRA hRB] at hab
  have hd := hdvd _ a b hb hab
  -- the remainders are `3^J` times polynomials
  have hdA : Polynomial.C (3 ^ J : ℤ) ∣ RA := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i < 3 ^ k
    · exact (hd ⟨i, hi⟩).1
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero _
  have hdB : Polynomial.C (3 ^ J : ℤ) ∣ RB := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i < 3 ^ k
    · exact (hd ⟨i, hi⟩).2
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero _
  obtain ⟨SA, hSA⟩ := hdA
  obtain ⟨SB, hSB⟩ := hdB
  have hTF : aeval T F = 0 := by simp [hF, hT]
  rw [thetaP, map_add, map_add, map_mul, map_mul, hTF, zero_mul, zero_mul, add_zero, add_zero,
    hSA, hSB, map_mul, map_mul, aeval_C, end_mul_apply, end_mul_apply, algebraMap_int_eq,
    eq_intCast, AddMonoid.End.intCast_apply, AddMonoid.End.intCast_apply, hq, hq, add_zero]


/-- `1 + T` is injective on a group killed by `3^J` where `T^(3^k) = 1`. -/
theorem one_add_injective {T : AddMonoid.End Gr} (hT : T ^ 3 ^ k = 1)
    (hq : ∀ x : Gr, (3 ^ J : ℤ) • x = 0) {x : Gr} (hx : (1 + T) x = 0) : x = 0 := by
  have hS := geom_sum_mul_neg (-T) (3 ^ k)
  rw [sub_neg_eq_add, Odd.neg_pow (Odd.pow (by decide)), hT, sub_neg_eq_add] at hS
  have h2 : (2 : ℤ) • x = 0 := by
    have := congrArg (fun f : AddMonoid.End Gr => f x) hS
    simp only [end_mul_apply, hx, map_zero] at this
    rw [end_add_apply, end_one_apply] at this
    rw [two_zsmul]; exact this.symm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * m = 3 ^ J + 1 := by
    have : Odd ((3 : ℤ) ^ J) := Odd.pow (by decide)
    obtain ⟨m, hm⟩ := this
    exact ⟨m + 1, by rw [hm]; ring⟩
  calc x = (2 * m - 3 ^ J) • x := by rw [hm]; simp
    _ = m • ((2 : ℤ) • x) - (3 ^ J : ℤ) • x := by rw [sub_smul, mul_comm, mul_smul]
    _ = 0 := by rw [h2, hq, smul_zero, sub_zero]

/-! The map `Θ`, read on coordinates. -/

open Classical in
/-- `Θ y = A(T) δ₁ + B(T) δ₂` for `y ≡ A(h) e₁ + B(h) e₂` modulo `3^J N + xN`. -/
noncomputable def thetaFun (T : AddMonoid.End Gr) (δ₁ δ₂ : Gr) (n₀ e₁ e₂ : CurveRing) (k J : ℕ)
    (y : CurveRing) : Gr :=
  if h : ∃ A B, y - combP e₁ e₂ A B ∈ modSub n₀ k J then
    thetaP T δ₁ δ₂ h.choose h.choose_spec.choose else 0

section Map

variable (T : AddMonoid.End Gr) (δ₁ δ₂ : Gr)
  (hzero : ∀ A B, combP e₁ e₂ A B ∈ modSub n₀ k J → thetaP T δ₁ δ₂ A B = 0)
  (hcoord : ∀ y ∈ lineSub n₀, ∃ A B, y - combP e₁ e₂ A B ∈ modSub n₀ k J)

include hzero

theorem thetaFun_eq {y : CurveRing} {A B : Polynomial ℤ} (h : y - combP e₁ e₂ A B ∈ modSub n₀ k J) :
    thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y = thetaP T δ₁ δ₂ A B := by
  have hex : ∃ A B, y - combP e₁ e₂ A B ∈ modSub n₀ k J := ⟨A, B, h⟩
  rw [thetaFun, dite_eq_left_of_eq_true (eq_true hex), ← sub_eq_zero, ← thetaP_sub]
  apply hzero
  rw [combP_sub]
  have := sub_mem h hex.choose_spec.choose_spec
  convert this using 1; abel

include hcoord

theorem thetaFun_add {y y' : CurveRing} (hy : y ∈ lineSub n₀) (hy' : y' ∈ lineSub n₀) :
    thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J (y + y') =
      thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y + thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y' := by
  obtain ⟨A, B, h⟩ := hcoord y hy
  obtain ⟨A', B', h'⟩ := hcoord y' hy'
  rw [thetaFun_eq T δ₁ δ₂ hzero h, thetaFun_eq T δ₁ δ₂ hzero h',
    thetaFun_eq T δ₁ δ₂ hzero (A := A + A') (B := B + B'), thetaP_add]
  have := add_mem h h'
  convert this using 1
  simp only [combP, map_add]; ring

/-- `Θ` on `N`. -/
noncomputable def theta : lineSub n₀ →+ Gr where
  toFun y := thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y
  map_zero' := by
    rw [thetaFun_eq T δ₁ δ₂ hzero (A := 0) (B := 0) (by simp [combP])]
    simp [thetaP]
  map_add' y y' := thetaFun_add T δ₁ δ₂ hzero hcoord y.2 y'.2

theorem theta_apply (y : lineSub n₀) :
    theta T δ₁ δ₂ hzero hcoord y = thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y := rfl

/-- **`Θ(h y) = T Θ(y)`**. -/
theorem thetaFun_h_mul {y : CurveRing} (hy : y ∈ lineSub n₀) :
    thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J ((hUnit : CurveRing) * y) =
      T (thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y) := by
  obtain ⟨A, B, h⟩ := hcoord y hy
  rw [thetaFun_eq T δ₁ δ₂ hzero h,
    thetaFun_eq T δ₁ δ₂ hzero (A := Polynomial.X * A) (B := Polynomial.X * B), thetaP_X_mul]
  have := mul_mem_modSub h_mem_lineSub_one h
  convert this using 1
  simp only [combP, map_mul, Polynomial.aeval_X]; ring

/-- **`Θ(g y) = S Θ(y)`**, from `(1 + h) g e_i` written on the basis, the same relations for
`S δ_i`, and `1 + T` injective. -/
theorem thetaFun_g_mul {S : AddMonoid.End Gr} (hTS : Commute T S)
    (hinj : ∀ x : Gr, (1 + T) x = 0 → x = 0) {A₁ B₁ A₂ B₂ : Polynomial ℤ}
    (hrel₁ : (1 + (hUnit : CurveRing)) * gUnit * e₁ = combP e₁ e₂ A₁ B₁)
    (hrel₂ : (1 + (hUnit : CurveRing)) * gUnit * e₂ = combP e₁ e₂ A₂ B₂)
    (hgr₁ : (1 + T) (S δ₁) = thetaP T δ₁ δ₂ A₁ B₁) (hgr₂ : (1 + T) (S δ₂) = thetaP T δ₁ δ₂ A₂ B₂)
    {y : CurveRing} (hy : y ∈ lineSub n₀) :
    thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J ((gUnit : CurveRing) * y) =
      S (thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y) := by
  obtain ⟨A, B, h⟩ := hcoord y hy
  have hgy : (gUnit : CurveRing) * y ∈ lineSub n₀ := mul_mem_lineSub g_mem_lineSub_one hy
  have h1 : thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J ((1 + (hUnit : CurveRing)) * (gUnit * y)) =
      (1 + T) (thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J (gUnit * y)) := by
    rw [add_mul, one_mul, thetaFun_add T δ₁ δ₂ hzero hcoord hgy
      (mul_mem_lineSub h_mem_lineSub_one hgy), thetaFun_h_mul T δ₁ δ₂ hzero hcoord hgy,
      end_add_apply, end_one_apply]
  have h2 : thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J ((1 + (hUnit : CurveRing)) * (gUnit * y)) =
      (1 + T) (S (thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y)) := by
    rw [thetaFun_eq T δ₁ δ₂ hzero h,
      thetaFun_eq T δ₁ δ₂ hzero (A := A * A₁ + B * A₂) (B := A * B₁ + B * B₂), thetaP_mul,
      ← hgr₁, ← hgr₂]
    · simp only [thetaP, map_add, ← end_mul_apply]
      have c : ∀ P, Polynomial.aeval T P * ((1 + T) * S) = (1 + T) * (S * Polynomial.aeval T P) :=
        fun P => by
          have c1 : Commute (Polynomial.aeval T P) (1 + T) :=
            (Commute.one_right _).add_right (commute_aeval (Commute.refl T) P)
          rw [← mul_assoc, c1.eq, mul_assoc, (commute_aeval hTS P).eq]
      rw [c, c]
    · have hc : (1 + (hUnit : CurveRing)) * gUnit ∈ lineSub 1 :=
        mul_mem_lineSub (add_mem one_mem_lineSub_one h_mem_lineSub_one) g_mem_lineSub_one
      have := mul_mem_modSub hc h
      convert this using 1
      simp only [combP] at hrel₁ hrel₂
      simp only [combP, map_add, map_mul]
      linear_combination (Polynomial.aeval (hUnit : CurveRing) A) * hrel₁ +
        (Polynomial.aeval (hUnit : CurveRing) B) * hrel₂
  rw [h1] at h2
  exact sub_eq_zero.1 (hinj (thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J (gUnit * y) -
    S (thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J y)) (by rw [map_sub, h2, sub_self]))

end Map

/-! ### An action of `ℤ²`: every `g^a h^c`, and the quotient `Q_L(N)` -/

section Action

variable (τ : Multiplicative (ℤ × ℤ) →* AddMonoid.End Gr) (δ₁ δ₂ : Gr)

/-- **`Θ(g^φ y) = τ(φ) Θ(y)`** for every `φ ∈ ℤ²`, from `h` and `g`. -/
theorem thetaFun_gpow_mul
    (hh : ∀ y ∈ lineSub n₀, thetaFun (τ (.ofAdd (0, 1))) δ₁ δ₂ n₀ e₁ e₂ k J ((hUnit : CurveRing) * y) =
      τ (.ofAdd (0, 1)) (thetaFun (τ (.ofAdd (0, 1))) δ₁ δ₂ n₀ e₁ e₂ k J y))
    (hg : ∀ y ∈ lineSub n₀, thetaFun (τ (.ofAdd (0, 1))) δ₁ δ₂ n₀ e₁ e₂ k J ((gUnit : CurveRing) * y) =
      τ (.ofAdd (1, 0)) (thetaFun (τ (.ofAdd (0, 1))) δ₁ δ₂ n₀ e₁ e₂ k J y))
    (φ : ℤ × ℤ) {y : CurveRing} (hy : y ∈ lineSub n₀) :
    thetaFun (τ (.ofAdd (0, 1))) δ₁ δ₂ n₀ e₁ e₂ k J ((gpow φ : CurveRing) * y) =
      τ (.ofAdd φ) (thetaFun (τ (.ofAdd (0, 1))) δ₁ δ₂ n₀ e₁ e₂ k J y) := by
  set Θ := thetaFun (τ (.ofAdd (0, 1))) δ₁ δ₂ n₀ e₁ e₂ k J
  let H : AddSubgroup (ℤ × ℤ) :=
    { carrier := {φ | ∀ y ∈ lineSub n₀, Θ ((gpow φ : CurveRing) * y) = τ (.ofAdd φ) (Θ y)}
      zero_mem' := fun y _ => by simp [gpow, end_one_apply]
      add_mem' := fun {φ ψ} hφ hψ y hy => by
        simp only [Set.mem_ofPred_eq] at hφ hψ ⊢
        rw [gpow_add, Units.val_mul, mul_assoc,
          hφ _ (mul_mem_lineSub (gpow_mem_lineSub_one ψ) hy), hψ y hy, ofAdd_add, map_mul,
          end_mul_apply]
      neg_mem' := fun {φ} hφ y hy => by
        simp only [Set.mem_ofPred_eq] at hφ ⊢
        have h1 := hφ _ (mul_mem_lineSub (gpow_mem_lineSub_one (-φ)) hy)
        rw [← mul_assoc, ← Units.val_mul, ← gpow_add, add_neg_cancel] at h1
        have h0 : gpow 0 = 1 := by simp [gpow]
        rw [h0, Units.val_one, one_mul] at h1
        rw [h1, ← end_mul_apply, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one,
          end_one_apply] }
  have h10 : ((1, 0) : ℤ × ℤ) ∈ H := fun y hy => by
    simpa [gpow] using hg y hy
  have h01 : ((0, 1) : ℤ × ℤ) ∈ H := fun y hy => by
    simpa [gpow] using hh y hy
  have : φ ∈ H := by
    have hφ : φ = φ.1 • ((1, 0) : ℤ × ℤ) + φ.2 • ((0, 1) : ℤ × ℤ) := by ext <;> simp
    rw [hφ]
    exact add_mem (zsmul_mem h10 _) (zsmul_mem h01 _)
  exact this y hy

/-- `I_L N ⊂ N`. -/
theorem levelSub_le_lineSub (n₀ : CurveRing) (L : AddSubgroup (ℤ × ℤ)) :
    levelSub n₀ L ≤ lineSub n₀ := by
  rw [levelSub, AddSubgroup.closure_le]
  rintro _ ⟨e, -, a, ha, rfl⟩
  rw [← z_mul_xp, mul_assoc]
  exact z_mul_mem_lineSub n₀ _

end Action


/-! ### `Θ` on `Q_L(N)/3^J` -/

section Package

variable (τ : Multiplicative (ℤ × ℤ) →* AddMonoid.End Gr) (δ₁ δ₂ : Gr) (L : AddSubgroup (ℤ × ℤ))

/-- **The map `Θ : Q_L(N)/3^J → Gr`** into a group killed by `3^J` with an action of `ℤ²`
trivial on `L ∋ (0, 3^k)`, sending `g^φ e_i` to `τ(φ) δ_i`, when `g` acts on `δ₁, δ₂` as it does
on `e₁, e₂` (`(1 + h) g e_i` on the basis). -/
theorem exists_thetaQ (hn₀ : n₀ = 1 ∨ n₀ = v) (he₁ : e₁ ∈ lineSub n₀) (he₂ : e₂ ∈ lineSub n₀)
    (hgen : ∀ y ∈ lineSub n₀, ∃ (a b : ℤ), ∃ w₁ ∈ lineSub n₀, ∃ w₂ ∈ lineSub n₀,
      y = a * e₁ + b * e₂ + 3 * w₁ + z * w₂)
    (hred : ∀ (αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)) (a b : CurveRing), b ∈ lineSub n₀ →
      combHom k e₁ e₂ αβ = 3 * a + hx k * b → polyOf αβ.1 = 0 ∧ polyOf αβ.2 = 0)
    (hq : ∀ x : Gr, (3 ^ J : ℤ) • x = 0) (hk : ((0 : ℤ), (3 : ℤ) ^ k) ∈ L)
    (hL : ∀ e ∈ L, τ (.ofAdd e) = 1) {A₁ B₁ A₂ B₂ : Polynomial ℤ}
    (hrel₁ : (1 + (hUnit : CurveRing)) * gUnit * e₁ = combP e₁ e₂ A₁ B₁)
    (hrel₂ : (1 + (hUnit : CurveRing)) * gUnit * e₂ = combP e₁ e₂ A₂ B₂)
    (hgr₁ : (1 + τ (.ofAdd (0, 1))) (τ (.ofAdd (1, 0)) δ₁) =
      thetaP (τ (.ofAdd (0, 1))) δ₁ δ₂ A₁ B₁)
    (hgr₂ : (1 + τ (.ofAdd (0, 1))) (τ (.ofAdd (1, 0)) δ₂) =
      thetaP (τ (.ofAdd (0, 1))) δ₁ δ₂ A₂ B₂) :
    ∃ Θ : (Quot n₀ L ⧸ nsmulSubgroup (Quot n₀ L) (3 ^ J)) →+ Gr, ∀ φ : ℤ × ℤ,
      Θ ((⟨(gpow φ : CurveRing) * e₁, mul_mem_lineSub (gpow_mem_lineSub_one φ) he₁⟩ :
        lineSub n₀) : Quot n₀ L) = τ (.ofAdd φ) δ₁ ∧
      Θ ((⟨(gpow φ : CurveRing) * e₂, mul_mem_lineSub (gpow_mem_lineSub_one φ) he₂⟩ :
        lineSub n₀) : Quot n₀ L) = τ (.ofAdd φ) δ₂ := by
  set T := τ (.ofAdd ((0 : ℤ), (1 : ℤ)))
  have hT : T ^ 3 ^ k = 1 := by
    rw [← map_pow, ← ofAdd_nsmul]
    convert hL _ hk using 3
    ext <;> simp
  have hdvd := dvd_of_combHom_eq hn₀ k hred J
  have hzero : ∀ A B, combP e₁ e₂ A B ∈ modSub n₀ k J → thetaP T δ₁ δ₂ A B = 0 :=
    fun A B h => thetaP_eq_zero he₁ he₂ hdvd hT hq δ₁ δ₂ h
  have hcoord : ∀ y ∈ lineSub n₀, ∃ A B, y - combP e₁ e₂ A B ∈ modSub n₀ k J := by
    intro y hy
    obtain ⟨αβ, a, -, w, hw, rfl⟩ := exists_gen k hgen J hy
    refine ⟨polyZ αβ.1, polyZ αβ.2, a, w, hw, ?_⟩
    rw [← combHom_eq_combP]; ring
  have hh := fun y hy => thetaFun_h_mul T δ₁ δ₂ hzero hcoord (y := y) hy
  have hTS : Commute T (τ (.ofAdd (1, 0))) := by
    change τ _ * τ _ = τ _ * τ _
    rw [← map_mul τ, ← map_mul τ, mul_comm]
  have hg := fun y hy => thetaFun_g_mul T δ₁ δ₂ hzero hcoord hTS
    (fun x hx => one_add_injective hT hq hx) hrel₁ hrel₂ hgr₁ hgr₂ (y := y) hy
  have hgp := thetaFun_gpow_mul τ δ₁ δ₂ hh hg
  -- `Θ` kills `I_L N`
  set Θ := theta T δ₁ δ₂ hzero hcoord
  have hlev : (levelSub n₀ L).addSubgroupOf (lineSub n₀) ≤ Θ.ker := by
    intro y hy
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    rw [AddMonoidHom.mem_ker]
    have : levelSub n₀ L ≤ (Θ.ker).map (lineSub n₀).subtype := by
      rw [levelSub, AddSubgroup.closure_le]
      rintro _ ⟨e, he, a, ha, rfl⟩
      have hm : ((gpow e : CurveRing) - 1) * a ∈ lineSub n₀ :=
        levelSub_le_lineSub n₀ L (AddSubgroup.subset_closure ⟨e, he, a, ha, rfl⟩)
      refine ⟨⟨_, hm⟩, ?_, rfl⟩
      show thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J (((gpow e : CurveRing) - 1) * a) = 0
      rw [sub_mul, one_mul, sub_eq_add_neg,
        thetaFun_add T δ₁ δ₂ hzero hcoord (mul_mem_lineSub (gpow_mem_lineSub_one e) ha)
          (neg_mem ha), hgp e ha, hL e he, end_one_apply]
      have := thetaFun_add T δ₁ δ₂ hzero hcoord ha (neg_mem ha)
      rw [add_neg_cancel, show thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J 0 = 0 from
        (theta T δ₁ δ₂ hzero hcoord).map_zero] at this
      exact this.symm
    obtain ⟨y', hy', hyy⟩ := this hy
    rwa [Subtype.ext hyy] at hy'
  let ΘQ : Quot n₀ L →+ Gr := QuotientAddGroup.lift _ Θ hlev
  have hnsmul : nsmulSubgroup (Quot n₀ L) (3 ^ J) ≤ ΘQ.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_nsmulSubgroup_iff.1 hx
    rw [AddMonoidHom.mem_ker, map_nsmul, ← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat, hq]
  refine ⟨QuotientAddGroup.lift _ ΘQ hnsmul, fun φ => ⟨?_, ?_⟩⟩
  · change thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J ((gpow φ : CurveRing) * e₁) = _
    rw [hgp φ he₁, thetaFun_eq T δ₁ δ₂ hzero (A := 1) (B := 0) (by simp [combP])]
    simp [thetaP, end_one_apply]
  · change thetaFun T δ₁ δ₂ n₀ e₁ e₂ k J ((gpow φ : CurveRing) * e₂) = _
    rw [hgp φ he₂, thetaFun_eq T δ₁ δ₂ hzero (A := 0) (B := 1) (by simp [combP])]
    simp [thetaP, end_one_apply]

end Package

end Theta

end CurveRing

end Sandpile
