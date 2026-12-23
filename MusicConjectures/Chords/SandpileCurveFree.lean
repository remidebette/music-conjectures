module

public import Mathlib.Algebra.CharP.Algebra
public import MusicConjectures.Chords.SandpileCurveSplit

/-!
# H₂: the lines are free modulo `(3^J, h^(3^k) − 1)`

Row G3 of `notes/problems/sandpile-h2-lean.md`. Put `x = h^(3^k) − 1`. Modulo `3^J N + xN` the
line `N` (`N = 𝔸` for the notes, `N = M` for the triads) has the basis `h^i e₁, h^i e₂`,
`i < 3^k`, over `ZMod 3^J`, with `e₁, e₂ = 1, g` for `𝔸` and `m₁, m₂ = v/2, z + v/2` for `M`
(`m₁ = 3/u` and `m₂ = b/u`, `b = 1 + g + h`, so that `u M` is the ideal `(3, b)` of the notes'
ring, `sandpile-tonnetz.md`, "Towards H₂" 2). So the graph side and `Q_L(N)` can be compared
modulo `3^J` on the same basis (G4).

* `Sandpile.CurveRing.exists_gen`: **generation**. Modulo `(3, z)` the line is spanned by
  `e₁, e₂` (`exists_gen_one`, `exists_gen_v`, from `O = ℤ₃ ⊕ ℤ₃ū`, G2); then modulo
  `(3, z^n)` by the `z^i e_k`, `i < n`, and `z^(3^k) ≡ x` modulo 3.
* `Sandpile.CurveRing.dvd_of_combHom_eq`: **independence**. Modulo 3 it is read on the two
  branches (`polyOf_eq_zero_one`, `polyOf_eq_zero_v`): a polynomial of degree below `3^k` in
  `h = 1 + X w` divisible by `X^(3^k)` is zero (`dvd_of_aeval_mul_eq`), and for the notes the
  gluing of the branches enters through the first two coefficients of `b ∈ 𝔸`. Then up to
  `3^J`, as `x` is regular modulo 3 and `(N : 3) = N` (`mem_lineSub_of_three_mul`).

Ours (elementary).
-/

@[expose] public section

open PowerSeries AddCommGroup IsLocalRing

namespace Sandpile

namespace CurveRing

/-! ### `1, ū` are independent in `O` -/

theorem eq_zero_of_sq_add (c₁ c₂ : ℤ_[3]) (h : c₁ ^ 2 + 3 * c₁ * c₂ + 3 * c₂ ^ 2 = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hred (c : ℤ_[3]) (hc : red c = 0) : ∃ d, c = 3 * d := exists_eq_three_mul hc
  have key : ∀ n : ℕ, ∀ c₁ c₂ : ℤ_[3], c₁ ^ 2 + 3 * c₁ * c₂ + 3 * c₂ ^ 2 = 0 →
      (3 : ℤ_[3]) ^ n ∣ c₁ ∧ (3 : ℤ_[3]) ^ n ∣ c₂ := by
    intro n
    induction n with
    | zero => intro _ _ _; simp
    | succ n ih =>
      intro c₁ c₂ h
      have h1 : red c₁ = 0 := by
        have := congrArg red h
        simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at this
        have h3 : (3 : ZMod 3) = 0 := rfl
        rw [h3] at this
        simpa using this
      obtain ⟨d₁, rfl⟩ := hred c₁ h1
      have h2 : red c₂ = 0 := by
        have h' : 3 * (3 * d₁ ^ 2 + 3 * d₁ * c₂ + c₂ ^ 2) = 0 := by linear_combination h
        have := (mul_eq_zero.1 h').resolve_left (by norm_num)
        have := congrArg red this
        simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at this
        have h3 : (3 : ZMod 3) = 0 := rfl
        rw [h3] at this
        simpa using this
      obtain ⟨d₂, rfl⟩ := hred c₂ h2
      have h' : 9 * (d₁ ^ 2 + 3 * d₁ * d₂ + 3 * d₂ ^ 2) = 0 := by linear_combination h
      obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := ih d₁ d₂ ((mul_eq_zero.1 h').resolve_left (by norm_num))
      exact ⟨⟨e₁, by rw [he₁]; ring⟩, ⟨e₂, by rw [he₂]; ring⟩⟩
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal ℤ_[3])
    (Ideal.IsMaximal.ne_top inferInstance)
  have hmem (c : ℤ_[3]) (hc : ∀ n : ℕ, (3 : ℤ_[3]) ^ n ∣ c) : c = 0 := by
    rw [← Ideal.mem_bot, ← hbot, Ideal.mem_iInf]
    intro n
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact_mod_cast hc n
  exact ⟨hmem _ fun n => (key n c₁ c₂ h).1, hmem _ fun n => (key n c₁ c₂ h).2⟩

/-- `1` and `ū` are independent over `ℤ₃` in `O = 𝔹/z𝔹`. -/
theorem eq_zero_of_const_add_mem {c₁ c₂ : ℤ_[3]}
    (h : constHom c₁ + constHom c₂ * u ∈ Ideal.span {z}) : c₁ = 0 ∧ c₂ = 0 := by
  apply eq_zero_of_sq_add
  have hU := u_sq_sub_mem
  have := (Ideal.span {z}).add_mem (Ideal.mul_mem_right
    (constHom c₁ + constHom c₂ * (3 - u)) _ h) (Ideal.mul_mem_left _ (constHom c₂ ^ 2) hU)
  have h0 := constHom_mul_mem_span_z (n₀ := 1) (Or.inl rfl)
    (l := c₁ ^ 2 + 3 * c₁ * c₂ + 3 * c₂ ^ 2) (by
      convert this using 1
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring)
  exact h0


/-! ### `(N : 3) = N` -/

theorem v_sub_mem : v - (6 - 2 * u) ∈ Ideal.span {z} :=
  Ideal.mem_span_singleton'.2 ⟨1 - u, by linear_combination z_mul_one_sub_u⟩

theorem mem_lineSub_of_three_mul {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) {w : CurveRing}
    (h : 3 * w ∈ lineSub n₀) : w ∈ lineSub n₀ := by
  obtain ⟨l, c, hc⟩ := exists_eq_of_mem_lineSub h
  obtain ⟨d₁, d₂, t, rfl⟩ := exists_eq_const_add w
  have h3 : (3 : ℤ_[3]) ≠ 0 := by norm_num
  rcases hn₀ with rfl | rfl
  · have hm : constHom (3 * d₁ - l) + constHom (3 * d₂) * u ∈ Ideal.span {z} :=
      Ideal.mem_span_singleton'.2 ⟨c - 3 * t, by
        simp only [map_sub, map_mul, map_ofNat, constHom_apply] at hc ⊢
        linear_combination -hc⟩
    have hd₂ : d₂ = 0 := (mul_eq_zero.1 (eq_zero_of_const_add_mem hm).2).resolve_left h3
    subst hd₂
    exact (mem_lineSub).2 ⟨d₁, Ideal.mem_span_singleton'.2 ⟨t, by
      simp only [constHom_apply, const, map_zero, zero_mul, add_zero]; ring⟩⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 v_sub_mem
    have hm : constHom (3 * d₁ - 6 * l) + constHom (3 * d₂ + 2 * l) * u ∈ Ideal.span {z} :=
      Ideal.mem_span_singleton'.2 ⟨c - 3 * t + constHom l * r, by
        simp only [map_sub, map_add, map_mul, map_ofNat, constHom_apply] at hc ⊢
        linear_combination -hc + mk (const l) * hr⟩
    obtain ⟨e₁, e₂⟩ := eq_zero_of_const_add_mem hm
    have hd₁ : d₁ = -3 * d₂ := by
      have : (3 : ℤ_[3]) * (d₁ + 3 * d₂) = 0 := by linear_combination e₁ + 3 * e₂
      linear_combination (mul_eq_zero.1 this).resolve_left h3
    refine (mem_lineSub).2 ⟨-(d₂ * half), Ideal.mem_span_singleton'.2
      ⟨t + constHom (d₂ * half) * r, ?_⟩⟩
    have h2 := two_mul_half
    simp only [map_mul, map_neg, constHom_apply, hd₁] at hr ⊢
    have hh : mk (const half) * 2 = 1 := mk_const_half_mul_two
    simp only [const, map_mul, map_neg, map_ofNat] at hr hh ⊢
    linear_combination (mk (C (C d₂)) * u - 3 * mk (C (C d₂))) * hh + mk (C (C d₂)) * mk (C (C half)) * hr


/-! ### Generators modulo `(3, z)` -/

theorem padicInt_exists_eq_int_add (l : ℤ_[3]) : ∃ (n : ℤ) (l' : ℤ_[3]), l = n + 3 * l' := by
  obtain ⟨l', hl'⟩ := exists_eq_three_mul (x := l - (((red l).val : ℕ) : ℤ)) (by
    simp only [map_sub, Int.cast_natCast, map_natCast, ZMod.natCast_zmod_val, sub_self])
  exact ⟨((red l).val : ℕ), l', by linear_combination hl'⟩

theorem constHom_mul_eq (l : ℤ_[3]) (e : CurveRing) :
    ∃ (n : ℤ) (l' : ℤ_[3]), constHom l * e = n * e + 3 * (constHom l' * e) := by
  obtain ⟨n, l', rfl⟩ := padicInt_exists_eq_int_add l
  exact ⟨n, l', by simp only [map_add, map_mul, map_intCast, map_ofNat]; ring⟩

theorem g_mem_lineSub_one : (gUnit : CurveRing) ∈ lineSub 1 :=
  mem_lineSub_of_sub_mem (Ideal.mem_span_singleton'.2 ⟨u - 1, by rw [g_eq]; ring⟩)

/-- `𝔸 = ℤ·1 + ℤ·g + 3𝔸 + z𝔸`. -/
theorem exists_gen_one {y : CurveRing} (hy : y ∈ lineSub 1) :
    ∃ (a b : ℤ), ∃ w₁ ∈ lineSub 1, ∃ w₂ ∈ lineSub 1,
      y = a * 1 + b * (gUnit : CurveRing) + 3 * w₁ + z * w₂ := by
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub hy
  obtain ⟨d₁, d₂, t, rfl⟩ := exists_eq_const_add c
  obtain ⟨n₁, l₁, h₁⟩ := constHom_mul_eq (l - d₂) 1
  obtain ⟨n₂, l₂, h₂⟩ := constHom_mul_eq d₂ (gUnit : CurveRing)
  refine ⟨n₁, n₂, constHom l₁ * 1 + constHom l₂ * gUnit,
    (lineSub 1).add_mem (const_mul_mem_lineSub l₁ (mem_lineSub_of_sub_mem (by simp)))
      (const_mul_mem_lineSub l₂ g_mem_lineSub_one),
    constHom (d₁ + d₂) * 1 + z * t, add_z_mul_mem_lineSub _
      (const_mul_mem_lineSub _ (mem_lineSub_of_sub_mem (by simp))), ?_⟩
  have hg := g_eq
  simp only [map_sub, map_add, constHom_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂ - mk (const d₂) * hg

/-- The two generators of `M`: `m₁ = v/2` and `m₂ = z + v/2` (so `3/u = m₁`, `b/u = m₂`). -/
noncomputable abbrev m₁ : CurveRing := mk (const half) * v

noncomputable abbrev m₂ : CurveRing := z + m₁

theorem m₁_mem : m₁ ∈ lineSub v := const_mul_mem_lineSub half (mem_lineSub_of_sub_mem (by simp))

theorem m₂_mem : m₂ ∈ lineSub v := by
  rw [m₂, add_comm]; exact add_z_mul_mem_lineSub 1 m₁_mem |> fun h => by simpa using h

theorem two_mul_m₁ : 2 * m₁ = v := by
  have := mk_const_half_mul_two
  linear_combination v * this

/-- `M = ℤ m₁ + ℤ m₂ + 3M + zM`. -/
theorem exists_gen_v {y : CurveRing} (hy : y ∈ lineSub v) :
    ∃ (a b : ℤ), ∃ w₁ ∈ lineSub v, ∃ w₂ ∈ lineSub v,
      y = a * m₁ + b * m₂ + 3 * w₁ + z * w₂ := by
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub hy
  obtain ⟨d₁, d₂, t, rfl⟩ := exists_eq_const_add c
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 v_sub_mem
  obtain ⟨n₁, l₁, h₁⟩ := constHom_mul_eq (2 * l - d₁) m₁
  obtain ⟨n₂, l₂, h₂⟩ := constHom_mul_eq d₁ m₂
  refine ⟨n₁, n₂, constHom l₁ * m₁ + constHom l₂ * m₂ + z * constHom d₂,
    add_z_mul_mem_lineSub _ ((lineSub v).add_mem (const_mul_mem_lineSub l₁ m₁_mem)
      (const_mul_mem_lineSub l₂ m₂_mem)),
    -(constHom d₂ * m₁) + z * (constHom d₂ * mk (const half) * r + t),
    add_z_mul_mem_lineSub _ ((lineSub v).neg_mem (const_mul_mem_lineSub d₂ m₁_mem)), ?_⟩
  have hh := mk_const_half_mul_two
  simp only [map_sub, map_mul, map_ofNat, constHom_apply] at h₁ h₂ ⊢
  simp only [m₂, m₁] at h₁ h₂ ⊢
  linear_combination h₁ + h₂ + (-(mk (const l)) * v + z * mk (const d₂) * (3 - u)) * hh -
    z * mk (const d₂) * mk (const half) * hr


/-! ### Generators modulo `(3^J, h^(3^k) − 1)` -/

/-- `x = h^(3^k) − 1`. -/
noncomputable abbrev hx (k : ℕ) : CurveRing := (hUnit : CurveRing) ^ 3 ^ k - 1

/-- The combinations `∑ α_i h^i e₁ + β_i h^i e₂` over `i < 3^k`. -/
noncomputable def combHom (k : ℕ) (e₁ e₂ : CurveRing) :
    (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ) →+ CurveRing where
  toFun αβ := ∑ i, ((αβ.1 i : CurveRing) * (hUnit : CurveRing) ^ (i : ℕ) * e₁ +
    (αβ.2 i : CurveRing) * (hUnit : CurveRing) ^ (i : ℕ) * e₂)
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem combHom_apply (k : ℕ) (e₁ e₂ : CurveRing) (αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)) :
    combHom k e₁ e₂ αβ = ∑ i, ((αβ.1 i : CurveRing) * (hUnit : CurveRing) ^ (i : ℕ) * e₁ +
      (αβ.2 i : CurveRing) * (hUnit : CurveRing) ^ (i : ℕ) * e₂) := rfl

theorem aeval_mul_mem_range {k : ℕ} (e₁ e₂ : CurveRing) {p : Polynomial ℤ}
    (hp : p.natDegree < 3 ^ k) :
    Polynomial.aeval (hUnit : CurveRing) p * e₁ ∈ (combHom k e₁ e₂).range ∧
      Polynomial.aeval (hUnit : CurveRing) p * e₂ ∈ (combHom k e₁ e₂).range := by
  have hsum := Polynomial.aeval_eq_sum_range' (R := ℤ) (x := (hUnit : CurveRing)) hp
  refine ⟨⟨(fun i => p.coeff i, 0), ?_⟩, ⟨(0, fun i => p.coeff i), ?_⟩⟩
  · rw [combHom_apply, hsum, Finset.sum_mul, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.smul_def]
  · rw [combHom_apply, hsum, Finset.sum_mul, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.smul_def]

theorem z_pow_mul_mem_lineSub {n₀ w : CurveRing} (hw : w ∈ lineSub n₀) (n : ℕ) :
    z ^ n * w ∈ lineSub n₀ := by
  rcases n with _ | n
  · simpa using hw
  · rw [pow_succ', mul_assoc]; exact z_mul_mem_lineSub _ _

theorem aeval_z_mul_mem_lineSub {n₀ w : CurveRing} (hw : w ∈ lineSub n₀) (q : Polynomial ℤ) :
    Polynomial.aeval z q * w ∈ lineSub n₀ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul]; exact (lineSub n₀).add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, eq_intCast (algebraMap ℤ CurveRing), mul_assoc, ← zsmul_eq_mul]
    exact (lineSub n₀).zsmul_mem (z_pow_mul_mem_lineSub hw n) a

theorem exists_add_pow_sub (k : ℕ) :
    ∃ q : Polynomial ℤ, (Polynomial.X + 1) ^ 3 ^ k - 1 - Polynomial.X ^ 3 ^ k = 3 * q := by
  have h0 : Polynomial.map (Int.castRingHom (ZMod 3))
      ((Polynomial.X + 1) ^ 3 ^ k - 1 - Polynomial.X ^ 3 ^ k) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, add_pow_char_pow, one_pow]
    ring
  have hmem : (Polynomial.X + 1) ^ 3 ^ k - 1 - Polynomial.X ^ 3 ^ k ∈
      RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod 3))) := h0
  rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  exact ⟨q, by rw [hq]; simp⟩

section Gen

variable {n₀ e₁ e₂ : CurveRing} (k : ℕ)
  (hgen : ∀ y ∈ lineSub n₀, ∃ (a b : ℤ), ∃ w₁ ∈ lineSub n₀, ∃ w₂ ∈ lineSub n₀,
    y = a * e₁ + b * e₂ + 3 * w₁ + z * w₂)

include hgen in
theorem exists_gen_z_pow {n : ℕ} (hn : n ≤ 3 ^ k) {y : CurveRing} (hy : y ∈ lineSub n₀) :
    ∃ s ∈ (combHom k e₁ e₂).range, ∃ a ∈ lineSub n₀, ∃ w ∈ lineSub n₀,
      y = s + 3 * a + z ^ n * w := by
  induction n with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, y, hy, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, a, ha, w, hw, rfl⟩ := ih (by omega)
    obtain ⟨a', b', w₁, hw₁, w₂, hw₂, rfl⟩ := hgen w hw
    have hz : z ^ n = Polynomial.aeval (hUnit : CurveRing) ((Polynomial.X - 1 : Polynomial ℤ) ^ n) := by
      simp [z]
    have hdeg : ((Polynomial.X - 1 : Polynomial ℤ) ^ n).natDegree < 3 ^ k := by
      have h1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_sub_C (1 : ℤ)
      rw [Polynomial.natDegree_pow, h1]; omega
    obtain ⟨h₁, h₂⟩ := aeval_mul_mem_range e₁ e₂ hdeg
    rw [← hz] at h₁ h₂
    refine ⟨s + a' • (z ^ n * e₁) + b' • (z ^ n * e₂),
      add_mem (add_mem hs (zsmul_mem h₁ _)) (zsmul_mem h₂ _),
      a + z ^ n * w₁, (lineSub n₀).add_mem ha (z_pow_mul_mem_lineSub hw₁ n), w₂, hw₂, ?_⟩
    simp only [zsmul_eq_mul]
    ring

include hgen in
theorem exists_gen_three {y : CurveRing} (hy : y ∈ lineSub n₀) :
    ∃ s ∈ (combHom k e₁ e₂).range, ∃ a ∈ lineSub n₀, ∃ w ∈ lineSub n₀,
      y = s + 3 * a + hx k * w := by
  obtain ⟨s, hs, a, ha, w, hw, rfl⟩ := exists_gen_z_pow k hgen le_rfl hy
  obtain ⟨q, hq⟩ := exists_add_pow_sub k
  have hq' := congrArg (Polynomial.aeval z) hq
  simp only [map_sub, map_pow, map_add, Polynomial.aeval_X, map_one, map_mul, map_ofNat] at hq'
  refine ⟨s, hs, a - Polynomial.aeval z q * w,
    (lineSub n₀).sub_mem ha (aeval_z_mul_mem_lineSub hw q), w, hw, ?_⟩
  have hzh : z + 1 = (hUnit : CurveRing) := by simp [z]
  rw [hzh] at hq'
  simp only [hx]
  linear_combination -w * hq'

include hgen in
/-- **Generation**: `N = ∑_(i < 3^k) ℤ h^i e₁ + ℤ h^i e₂ + 3^J N + x N`. -/
theorem exists_gen (J : ℕ) {y : CurveRing} (hy : y ∈ lineSub n₀) :
    ∃ αβ, ∃ a ∈ lineSub n₀, ∃ w ∈ lineSub n₀, y = combHom k e₁ e₂ αβ + 3 ^ J * a + hx k * w := by
  induction J generalizing y with
  | zero => exact ⟨0, y, hy, 0, zero_mem _, by simp⟩
  | succ J ih =>
    obtain ⟨αβ, a, ha, w, hw, rfl⟩ := ih hy
    obtain ⟨_, ⟨αβ', rfl⟩, a', ha', w', hw', rfl⟩ := exists_gen_three k hgen ha
    refine ⟨αβ + (3 ^ J : ℤ) • αβ', a', ha', w + 3 ^ J * w', (lineSub n₀).add_mem hw
      (by simpa [nsmul_eq_mul] using (lineSub n₀).nsmul_mem hw' (3 ^ J)), ?_⟩
    rw [map_add, map_zsmul, zsmul_eq_mul]
    push_cast
    ring

end Gen


/-! ### Polynomials in `h` on the branches -/

theorem constantCoeff_aeval (y : (ZMod 3)⟦X⟧) (q : Polynomial (ZMod 3)) :
    constantCoeff (Polynomial.aeval y q) = q.eval (constantCoeff y) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

/-- If `p(1 + X w) s` is divisible by `X^n` (`w`, `s` units), then `(T − 1)^n` divides `p`. -/
theorem dvd_of_aeval_mul_eq {p : Polynomial (ZMod 3)} {w s r : (ZMod 3)⟦X⟧} {n : ℕ}
    (hw : constantCoeff w ≠ 0) (hs : constantCoeff s ≠ 0)
    (h : Polynomial.aeval (1 + X * w) p * s = X ^ n * r) :
    (Polynomial.X - Polynomial.C 1) ^ n ∣ p := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 1
  set m := Polynomial.rootMultiplicity 1 p
  by_cases hmn : n ≤ m
  · rw [hq]; exact Dvd.dvd.mul_right (pow_dvd_pow _ hmn) _
  exfalso
  have hq1 : Polynomial.eval 1 q ≠ 0 := fun h0 => hdvd (Polynomial.dvd_iff_isRoot.2 h0)
  rw [hq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
    add_sub_cancel_left] at h
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  have h' : X ^ m * (w ^ m * Polynomial.aeval (1 + X * w) q * s - X * X ^ t * r) = 0 := by
    linear_combination h
  have := congrArg constantCoeff ((mul_eq_zero.1 h').resolve_left (pow_ne_zero _ X_ne_zero))
  simp only [map_sub, map_mul, map_pow, constantCoeff_aeval, constantCoeff_X, zero_mul,
    sub_zero, map_zero, map_add, map_one, add_zero] at this
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hw) hq1) hs this

theorem eq_C_mul_of_dvd {p : Polynomial (ZMod 3)} {n : ℕ}
    (h : (Polynomial.X - Polynomial.C 1) ^ n ∣ p) (hp : p.natDegree ≤ n) :
    ∃ c, p = Polynomial.C c * (Polynomial.X - Polynomial.C 1) ^ n := by
  obtain ⟨q, rfl⟩ := h
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  have hmon : ((Polynomial.X - Polynomial.C (1 : ZMod 3)) ^ n).Monic :=
    (Polynomial.monic_X_sub_C 1).pow n
  rw [hmon.natDegree_mul' hq, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hp
  refine ⟨q.coeff 0, ?_⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)]
  simp [mul_comm]

/-- The polynomial `∑ ᾱ_i T^i` over `F₃`. -/
noncomputable def polyOf {n : ℕ} (α : Fin n → ℤ) : Polynomial (ZMod 3) :=
  ∑ i, Polynomial.C ((α i : ZMod 3)) * Polynomial.X ^ (i : ℕ)

theorem natDegree_polyOf_lt {n : ℕ} (hn : 0 < n) (α : Fin n → ℤ) :
    (polyOf α).natDegree < n := by
  have : (polyOf α).natDegree ≤ n - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

theorem coeff_polyOf {n : ℕ} (α : Fin n → ℤ) (i : Fin n) : (polyOf α).coeff i = α i := by
  rw [polyOf, Polynomial.finsetSum_coeff]
  simp [Fin.val_inj]

theorem three_dvd_of_polyOf_eq_zero {n : ℕ} {α : Fin n → ℤ} (h : polyOf α = 0) (i : Fin n) :
    (3 : ℤ) ∣ α i := by
  have := coeff_polyOf α i
  rw [h, Polynomial.coeff_zero] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 this.symm

theorem branch_combHom (f : CurveRing →+* (ZMod 3)⟦X⟧) (k : ℕ) (e₁ e₂ : CurveRing)
    (αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)) :
    f (combHom k e₁ e₂ αβ) = Polynomial.aeval (f hUnit) (polyOf αβ.1) * f e₁ +
      Polynomial.aeval (f hUnit) (polyOf αβ.2) * f e₂ := by
  simp only [combHom_apply, polyOf, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib, map_add,
    map_mul, map_pow, map_intCast, Polynomial.aeval_X]

theorem branchU_z_eq : branchU z = X * -(1 - X)⁻¹ := by
  have h := branchU_z_mul
  have hu : constantCoeff (1 - X : (ZMod 3)⟦X⟧) ≠ 0 := by simp
  have hinv := PowerSeries.mul_inv_cancel (1 - X : (ZMod 3)⟦X⟧) hu
  linear_combination (1 - X : (ZMod 3)⟦X⟧)⁻¹ * h - branchU z * hinv

theorem constantCoeff_wU : constantCoeff (-(1 - X : (ZMod 3)⟦X⟧)⁻¹) = -1 := by
  simp [PowerSeries.constantCoeff_inv]

theorem branchU_h : branchU hUnit = 1 + branchU z := by simp [z]

theorem branchV_h : branchV hUnit = 1 + X := by rw [← branchV_z]; simp [z]

/-- `F₃⟦X⟧` has characteristic 3. -/
instance : CharP (ZMod 3)⟦X⟧ 3 := charP_of_injective_algebraMap PowerSeries.C_injective 3

theorem three_eq_zero_series : (3 : (ZMod 3)⟦X⟧) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 3)⟦X⟧ 3

theorem branchU_hx (k : ℕ) : branchU (hx k) = branchU z ^ 3 ^ k := by
  simp only [hx, map_sub, map_pow, map_one, branchU_h, add_pow_char_pow, one_pow,
    add_sub_cancel_left]

theorem branchV_hx (k : ℕ) : branchV (hx k) = X ^ 3 ^ k := by
  simp only [hx, map_sub, map_pow, map_one, branchV_h, add_pow_char_pow, one_pow,
    add_sub_cancel_left]


/-! ### Independence modulo `(3, x)` -/

theorem coeff_one_add_of_mem_lineSub_one {b : CurveRing} (hb : b ∈ lineSub 1) :
    coeff 1 (branchU b) + coeff 1 (branchV b) = 0 := by
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub hb
  have hc := constantCoeff_branchU_eq_branchV c
  simp only [map_add, map_mul, mul_one, branchU_const, branchV_const, branchU_z_eq,
    branchV_z, coeff_C, one_ne_zero, ite_false, zero_add, mul_assoc, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff, map_mul]
  rw [constantCoeff_wU, hc]; ring

theorem constantCoeff_of_mem_lineSub_v {b : CurveRing} (hb : b ∈ lineSub v) :
    constantCoeff (branchU b) = 0 ∧ constantCoeff (branchV b) = 0 := by
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub hb
  simp only [map_add, map_mul, branchU_const, branchV_const, branchU_v, branchV_v,
    branchU_z_eq, branchV_z, mul_zero, zero_add, constantCoeff_X, zero_mul, mul_assoc]
  simp

theorem branchU_g : branchU gUnit = 1 + X := by
  have h := branchU_z_mul
  rw [g_eq]; simp only [map_add, map_one, map_mul, map_sub, branchU_u]
  linear_combination -h

theorem branchV_g : branchV gUnit = 1 - X := by
  rw [g_eq]; simp only [map_add, map_one, map_mul, map_sub, branchV_z, branchV_u]; ring

theorem exists_branchU_z_eq : ∃ w : (ZMod 3)⟦X⟧, branchU z = X * w ∧ constantCoeff w = -1 ∧
    w * (1 - X) = -1 := by
  have hu : constantCoeff (1 - X : (ZMod 3)⟦X⟧) ≠ 0 := by simp
  refine ⟨-(1 - X)⁻¹, branchU_z_eq, constantCoeff_wU, ?_⟩
  have := PowerSeries.inv_mul_cancel (1 - X : (ZMod 3)⟦X⟧) hu
  linear_combination -this

theorem aeval_X_sub_C_one (y : (ZMod 3)⟦X⟧) :
    Polynomial.aeval y (Polynomial.X - Polynomial.C (1 : ZMod 3)) = y - 1 := by simp

/-- **The notes modulo 3**: `∑ ᾱ_i h^i + β̄_i h^i g ∈ 3𝔸 + x𝔸` only for `ᾱ = β̄ = 0`. -/
theorem polyOf_eq_zero_one {k : ℕ} {αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)}
    {a b : CurveRing} (hb : b ∈ lineSub 1)
    (h : combHom k 1 gUnit αβ = 3 * a + hx k * b) : polyOf αβ.1 = 0 ∧ polyOf αβ.2 = 0 := by
  have hN0 : 0 < 3 ^ k := by positivity
  obtain ⟨w, hzU, hw, hw1⟩ := exists_branchU_z_eq
  have hw0 : constantCoeff w ≠ 0 := by rw [hw]; decide
  have h3 := three_eq_zero_series
  have eU := congrArg branchU h
  have eV := congrArg branchV h
  rw [branch_combHom] at eU eV
  simp only [map_add, map_mul, map_ofNat, map_one, mul_one, branchU_g, branchV_g, branchU_hx,
    branchV_hx, branchU_h, branchV_h, h3, zero_mul, zero_add] at eU eV
  rw [hzU] at eU
  have hA : (polyOf αβ.1).natDegree < 3 ^ k := natDegree_polyOf_lt hN0 _
  have hB : (polyOf αβ.2).natDegree < 3 ^ k := natDegree_polyOf_lt hN0 _
  have h1 := coeff_one_add_of_mem_lineSub_one hb
  have h0 := constantCoeff_branchU_eq_branchV b
  generalize polyOf αβ.1 = A at eU eV hA ⊢
  generalize polyOf αβ.2 = B at eU eV hB ⊢
  generalize branchU b = bU at eU h1 h0
  generalize branchV b = bV at eV h1 h0
  -- branch `u = 0`: `C(h) = X^N b_V` with `C = A + (2 − T) B`
  set Cp : Polynomial (ZMod 3) := A + (2 - Polynomial.X) * B with hCp
  have eC : Polynomial.aeval (1 + X * 1) Cp * 1 = X ^ 3 ^ k * bV := by
    simp only [Cp, map_add, map_mul, map_sub, map_ofNat, Polynomial.aeval_X, mul_one]
    linear_combination eV
  have hCdeg : Cp.natDegree ≤ 3 ^ k := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : (2 - Polynomial.X : Polynomial (ZMod 3)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    omega
  obtain ⟨c, hc⟩ := eq_C_mul_of_dvd (dvd_of_aeval_mul_eq (w := 1) (s := 1) (by simp) (by simp) eC)
    hCdeg
  have hbV : bV = C c := by
    rw [hc] at eC
    simp only [map_mul, map_pow, aeval_X_sub_C_one, Polynomial.aeval_C, mul_one,
      algebraMap_eq, add_sub_cancel_left] at eC
    have := (mul_eq_zero.1 (show X ^ 3 ^ k * (C c - bV) = 0 by linear_combination eC)).resolve_left
      (pow_ne_zero _ X_ne_zero)
    linear_combination -this
  subst hbV
  -- `b_U − c` has order at least two
  obtain ⟨E, hE⟩ : X ^ 2 ∣ bU - C c := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [h0]
    · simp only [map_sub, coeff_C, one_ne_zero, ite_false, sub_zero]
      simpa using h1
  -- branch `v = 0`: `(1 + h) g = −h`, so `D(h) = (1 + h) x b_U`
  have hgU : (1 + (1 + X * w)) * (1 + X) = -(1 + X * w) := by
    linear_combination (-X) * hw1 + (1 + X + X * w) * h3
  set hU := 1 + X * w with hhU
  have hD : (1 + hU) * Polynomial.aeval hU A - hU * Polynomial.aeval hU B =
      (1 + hU) * ((X * w) ^ 3 ^ k * bU) := by
    linear_combination (1 + hU) * eU - (Polynomial.aeval hU B) * hgU
  have hCU : Polynomial.aeval hU A + (2 - hU) * Polynomial.aeval hU B = C c * (X * w) ^ 3 ^ k := by
    have := congrArg (Polynomial.aeval hU) hc
    simp only [hCp, map_add, map_mul, map_sub, map_ofNat, Polynomial.aeval_X, map_pow,
      Polynomial.aeval_C, algebraMap_eq, map_one] at this
    rw [this, hhU]; ring
  have eB : Polynomial.aeval hU B * w ^ 2 = X ^ 3 ^ k * ((1 + hU) * w ^ 3 ^ k * E) := by
    have : X ^ 2 * (Polynomial.aeval hU B * w ^ 2 - X ^ 3 ^ k * ((1 + hU) * w ^ 3 ^ k * E)) =
        0 := by
      linear_combination hD - (1 + hU) * hCU + ((1 + hU) * (X * w) ^ 3 ^ k) * hE +
        (Polynomial.aeval hU B) * h3
    linear_combination (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ X_ne_zero)
  have hB0 : B = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt
    (dvd_of_aeval_mul_eq hw0 (by rw [map_pow, hw]; decide) eB)
    (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]; omega)
  refine ⟨?_, hB0⟩
  have hAc : A = Polynomial.C c * (Polynomial.X - Polynomial.C 1) ^ 3 ^ k := by
    rw [← hc, hCp, hB0, mul_zero, add_zero]
  exact Polynomial.eq_zero_of_dvd_of_natDegree_lt ⟨Polynomial.C c, by rw [hAc, mul_comm]⟩
    (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]; omega)

/-- **The triads modulo 3**: `∑ ᾱ_i h^i m₁ + β̄_i h^i m₂ ∈ 3M + xM` only for `ᾱ = β̄ = 0`. -/
theorem polyOf_eq_zero_v {k : ℕ} {αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)}
    {a b : CurveRing} (hb : b ∈ lineSub v)
    (h : combHom k m₁ m₂ αβ = 3 * a + hx k * b) : polyOf αβ.1 = 0 ∧ polyOf αβ.2 = 0 := by
  have hN0 : 0 < 3 ^ k := by positivity
  obtain ⟨w, hzU, hw, -⟩ := exists_branchU_z_eq
  have hw0 : constantCoeff w ≠ 0 := by rw [hw]; decide
  have h3 := three_eq_zero_series
  obtain ⟨hbU, hbV⟩ := constantCoeff_of_mem_lineSub_v hb
  obtain ⟨bU, hbU'⟩ := (PowerSeries.X_dvd_iff).2 hbU
  obtain ⟨bV, hbV'⟩ := (PowerSeries.X_dvd_iff).2 hbV
  have eU := congrArg branchU h
  have eV := congrArg branchV h
  rw [branch_combHom] at eU eV
  simp only [m₂, m₁, map_add, map_mul, map_ofNat, branchU_hx, branchV_hx, branchU_h, branchV_h,
    branchU_v, branchV_v, branchU_const, branchV_const, red_half, h3, zero_mul, zero_add,
    mul_zero, add_zero, branchV_z] at eU eV
  rw [hzU] at eU
  rw [hbU'] at eU
  rw [hbV'] at eV
  have hA : (polyOf αβ.1).natDegree < 3 ^ k := natDegree_polyOf_lt hN0 _
  have hB : (polyOf αβ.2).natDegree < 3 ^ k := natDegree_polyOf_lt hN0 _
  have eA : Polynomial.aeval (1 + X * 1) (polyOf αβ.1) * 2 = X ^ 3 ^ k * bV := by
    have : X * (Polynomial.aeval (1 + X * 1) (polyOf αβ.1) * 2 - X ^ 3 ^ k * bV) = 0 := by
      rw [mul_one]
      linear_combination eV - (Polynomial.aeval (1 + X) (polyOf αβ.2) * X) * h3
    linear_combination (mul_eq_zero.1 this).resolve_left X_ne_zero
  have eB : Polynomial.aeval (1 + X * w) (polyOf αβ.2) * w = X ^ 3 ^ k * (w ^ 3 ^ k * bU) := by
    have : X * (Polynomial.aeval (1 + X * w) (polyOf αβ.2) * w - X ^ 3 ^ k * (w ^ 3 ^ k * bU)) =
        0 := by
      linear_combination eU
    linear_combination (mul_eq_zero.1 this).resolve_left X_ne_zero
  have hdeg : ((Polynomial.X - Polynomial.C (1 : ZMod 3)) ^ 3 ^ k).natDegree = 3 ^ k := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  refine ⟨Polynomial.eq_zero_of_dvd_of_natDegree_lt
    (dvd_of_aeval_mul_eq (by simp) (by rw [map_ofNat]; decide) eA) (by omega),
    Polynomial.eq_zero_of_dvd_of_natDegree_lt (dvd_of_aeval_mul_eq hw0 hw0 eB) (by omega)⟩


/-! ### Independence modulo `(3^J, x)` -/

theorem three_ne_zero' : (3 : CurveRing) ≠ 0 := fun h =>
  three_notMem_span_z (by rw [h]; exact zero_mem _)

theorem hx_ne_zero_branch (k : ℕ) : branchU (hx k) ≠ 0 ∧ branchV (hx k) ≠ 0 := by
  obtain ⟨w, hzU, hw, -⟩ := exists_branchU_z_eq
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, map_zero] at hw; exact absurd hw (by decide)
  rw [branchU_hx, branchV_hx, hzU]
  exact ⟨pow_ne_zero _ (mul_ne_zero X_ne_zero hw0), pow_ne_zero _ X_ne_zero⟩

/-- `x` is regular modulo 3: `x b ∈ 3𝔹` gives `b ∈ 3𝔹`. -/
theorem exists_eq_three_mul_of_hx_mul {k : ℕ} {b c : CurveRing} (h : hx k * b = 3 * c) :
    ∃ b', b = 3 * b' := by
  have hU := congrArg branchU h
  have hV := congrArg branchV h
  simp only [map_mul, map_ofNat, three_eq_zero_series, zero_mul] at hU hV
  obtain ⟨h1, h2⟩ := hx_ne_zero_branch k
  exact (branchU_eq_zero_and_branchV_eq_zero_iff b).1
    ⟨(mul_eq_zero.1 hU).resolve_left h1, (mul_eq_zero.1 hV).resolve_left h2⟩

theorem combHom_three_smul (k : ℕ) (e₁ e₂ : CurveRing)
    (αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)) :
    combHom k e₁ e₂ ((3 : ℤ) • αβ) = 3 * combHom k e₁ e₂ αβ := by
  rw [map_zsmul, zsmul_eq_mul]; norm_num

/-- **Independence**: `∑ α_i h^i e₁ + β_i h^i e₂ ∈ 3^J N + xN` only when `3^J` divides every
`α_i`, `β_i`, given the same modulo 3. -/
theorem dvd_of_combHom_eq {n₀ e₁ e₂ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) (k : ℕ)
    (hred : ∀ (αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)) (a b : CurveRing), b ∈ lineSub n₀ →
      combHom k e₁ e₂ αβ = 3 * a + hx k * b → polyOf αβ.1 = 0 ∧ polyOf αβ.2 = 0)
    (J : ℕ) : ∀ (αβ : (Fin (3 ^ k) → ℤ) × (Fin (3 ^ k) → ℤ)) (a b : CurveRing), b ∈ lineSub n₀ →
      combHom k e₁ e₂ αβ = 3 ^ J * a + hx k * b →
        ∀ i, (3 ^ J : ℤ) ∣ αβ.1 i ∧ (3 ^ J : ℤ) ∣ αβ.2 i := by
  induction J with
  | zero => intro _ _ _ _ _ i; simp
  | succ J ih =>
    intro αβ a b hb h i
    obtain ⟨h₁, h₂⟩ := hred αβ (3 ^ J * a) b hb (by rw [h]; ring)
    choose α' hα' using fun i => three_dvd_of_polyOf_eq_zero h₁ i
    choose β' hβ' using fun i => three_dvd_of_polyOf_eq_zero h₂ i
    have hαβ : αβ = (3 : ℤ) • (α', β') := by
      ext j
      · simp [hα']
      · simp [hβ']
    rw [hαβ, combHom_three_smul] at h
    obtain ⟨b', rfl⟩ := exists_eq_three_mul_of_hx_mul (k := k) (b := b) (c := combHom k e₁ e₂ (α', β') - 3 ^ J * a)
      (by linear_combination -h)
    have hb' := mem_lineSub_of_three_mul hn₀ hb
    have h' : combHom k e₁ e₂ (α', β') = 3 ^ J * a + hx k * b' := by
      have : (3 : CurveRing) * (combHom k e₁ e₂ (α', β') - 3 ^ J * a - hx k * b') = 0 := by
        linear_combination h
      linear_combination (mul_eq_zero.1 this).resolve_left three_ne_zero'
    obtain ⟨d₁, d₂⟩ := ih (α', β') a b' hb' h' i
    rw [hαβ]
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, pow_succ']
    exact ⟨mul_dvd_mul_left 3 d₁, mul_dvd_mul_left 3 d₂⟩

end CurveRing

end Sandpile
