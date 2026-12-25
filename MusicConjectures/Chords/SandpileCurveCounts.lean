module

public import MusicConjectures.Chords.SandpileCurveModules
public import MusicConjectures.Chords.SandpileStepCount

/-!
# H₂, row E3: the steps for the quotients of `𝔸` and `M`

For a lattice `L ⊂ ℤ²` (exponents `a + c(1 + ω)`, as in `SandpileCurvePowers.lean`) and
`N = lineSub n₀` (`𝔸` for `n₀ = 1`, `M` for `n₀ = v`), `I_L N` is `levelSub n₀ L`, the
subgroup spanned by the `(g^e − 1) n`, `e ∈ L`, `n ∈ N`, and `Q_L(N) = N / I_L N`
(`notes/problems/sandpile-h2-pairs.md`, §1). For a step `L' = ⟨f₁, 3f₂⟩ ⊂ L = ⟨f₁, f₂⟩` in which
`f₂` has the larger valuation (`d_(v(f₁)) + 2 ≤ d_(v(f₂))`; pairs §4 can always choose such a
basis, `SandpileH2Lattice.lean`), the map `Q_(L')(N) → Q_L(N)` is a step of
`SandpileH2Chain.lean`: its kernel is the 3-torsion, and both sides have as many elements killed
by 3. This is the content of Proposition 3 of pairs §3, proved here without counting: by
`SandpileStepCount.lean` it is enough that

* `3 I_L N ⊂ I_(L') N` (Proposition 2, `Sandpile.CurveRing.three_mul_mem_pairSub`),
* `(I_(L') N : 3) = I_L N` in `N` (`Sandpile.CurveRing.mem_pairSub_of_three_mul_mem`: reduce to
  `(J : 3) = I'` of Proposition 1, after reading on the branches that the coefficient of `x₁'`
  is divisible by 3),
* `I_L N ⊂ 3N + I_(L') N` (`Sandpile.CurveRing.exists_sub_three_mem_pairSub`: `x₂'` has order
  at least `n₁ + 2` on both branches, so it lies in `z x₁' 𝔹 + 3𝔹`).

* `Sandpile.CurveRing.levelSub_closure_pair`: `I_L N = z x₁' N + z x₂' N` for a basis.
* `Sandpile.CurveRing.step_quotient`: the step, at a basis.

Ours.
-/

@[expose] public section

open PowerSeries IsLocalRing

namespace Sandpile

namespace CurveRing

/-! ### The submodules `N` -/

theorem z_mul_mem_lineSub (n₀ c : CurveRing) : z * c ∈ lineSub n₀ :=
  mem_lineSub_of_mem_span (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self z))

theorem add_z_mul_mem_lineSub {n₀ a : CurveRing} (c : CurveRing) (ha : a ∈ lineSub n₀) :
    a + z * c ∈ lineSub n₀ :=
  (lineSub n₀).add_mem ha (z_mul_mem_lineSub n₀ c)

theorem const_mul_add_mem_lineSub (n₀ : CurveRing) (l : ℤ_[3]) (c : CurveRing) :
    mk (const l) * n₀ + z * c ∈ lineSub n₀ := by
  refine add_z_mul_mem_lineSub c ⟨l, ?_⟩
  simp

theorem exists_eq_of_mem_lineSub {n₀ a : CurveRing} (ha : a ∈ lineSub n₀) :
    ∃ l c, a = mk (const l) * n₀ + z * c := by
  obtain ⟨l, hl⟩ := (mem_lineSub).1 ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hl
  exact ⟨l, c, by linear_combination -hc⟩

theorem mem_lineSub_of_sub_mem {n₀ B : CurveRing} (h : B - n₀ ∈ Ideal.span {z}) :
    B ∈ lineSub n₀ :=
  (mem_lineSub).2 ⟨1, by simpa [const] using h⟩

/-- `z x N + z y N`. -/
noncomputable def pairSub (n₀ x y : CurveRing) : AddSubgroup CurveRing where
  carrier := {w | ∃ a ∈ lineSub n₀, ∃ b ∈ lineSub n₀, w = z * x * a + z * y * b}
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a + a', (lineSub n₀).add_mem ha ha', b + b', (lineSub n₀).add_mem hb hb', by ring⟩
  zero_mem' := ⟨0, (lineSub n₀).zero_mem, 0, (lineSub n₀).zero_mem, by ring⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, (lineSub n₀).neg_mem ha, -b, (lineSub n₀).neg_mem hb, by ring⟩

theorem mem_pairSub {n₀ x y w : CurveRing} :
    w ∈ pairSub n₀ x y ↔ ∃ a ∈ lineSub n₀, ∃ b ∈ lineSub n₀, w = z * x * a + z * y * b :=
  Iff.rfl

theorem pairSub_le_lineSub (n₀ x y : CurveRing) : pairSub n₀ x y ≤ lineSub n₀ := by
  rintro _ ⟨a, -, b, -, rfl⟩
  have := z_mul_mem_lineSub n₀ (x * a + y * b)
  convert this using 1; ring

/-- `I_L N`: spanned by the `(g^e − 1) n`, `e ∈ L`, `n ∈ N`. -/
noncomputable def levelSub (n₀ : CurveRing) (L : AddSubgroup (ℤ × ℤ)) : AddSubgroup CurveRing :=
  AddSubgroup.closure {w | ∃ e ∈ L, ∃ a ∈ lineSub n₀, w = ((gpow e : CurveRing) - 1) * a}

/-- **`I_L N` at a basis**: `z x₁' N + z x₂' N`. -/
theorem levelSub_closure_pair (n₀ : CurveRing) (f₁ f₂ : ℤ × ℤ) :
    levelSub n₀ (AddSubgroup.closure {f₁, f₂}) = pairSub n₀ (xp f₁) (xp f₂) := by
  apply le_antisymm
  · rw [levelSub, AddSubgroup.closure_le]
    rintro _ ⟨e, he, a, ha, rfl⟩
    rw [← z_mul_xp]
    induction he using AddSubgroup.closure_induction generalizing a with
    | mem e he =>
      rcases he with rfl | rfl
      · exact ⟨a, ha, 0, (lineSub n₀).zero_mem, by ring⟩
      · exact ⟨0, (lineSub n₀).zero_mem, a, ha, by ring⟩
    | zero => rw [xp_zero, mul_zero, zero_mul]; exact (pairSub n₀ _ _).zero_mem
    | add e e' _ _ ih ih' =>
      simp only [SetLike.mem_coe] at ih ih' ⊢
      have h1 := ih (a + z * (xp e' * a)) (add_z_mul_mem_lineSub _ ha)
      have h2 := ih' a ha
      convert (pairSub n₀ _ _).add_mem h1 h2 using 1
      rw [xp_add]; ring
    | neg e _ ih =>
      simp only [SetLike.mem_coe] at ih ⊢
      have hg : -((gpow (-e) : CurveRing) * a) ∈ lineSub n₀ := by
        refine (lineSub n₀).neg_mem ?_
        have : (gpow (-e) : CurveRing) = 1 + z * xp (-e) := by rw [z_mul_xp]; ring
        rw [this, add_mul, one_mul, mul_assoc]
        exact add_z_mul_mem_lineSub _ ha
      convert ih _ hg using 1
      rw [xp_neg]; ring
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    refine (levelSub n₀ _).add_mem (AddSubgroup.subset_closure ?_)
      (AddSubgroup.subset_closure ?_)
    · exact ⟨f₁, AddSubgroup.subset_closure (by simp), a, ha, by rw [← z_mul_xp]⟩
    · exact ⟨f₂, AddSubgroup.subset_closure (by simp), b, hb, by rw [← z_mul_xp]⟩

/-! ### Orders on the branches -/

theorem exists_branchU_z : ∃ w, branchU z = X * w ∧ constantCoeff w ≠ 0 := by
  have h := branchU_z_mul
  have hu : constantCoeff (1 - X : (ZMod 3)⟦X⟧) ≠ 0 := by simp
  refine ⟨-(1 - X)⁻¹, ?_, ?_⟩
  · have hinv := PowerSeries.mul_inv_cancel (1 - X : (ZMod 3)⟦X⟧) hu
    linear_combination (1 - X : (ZMod 3)⟦X⟧)⁻¹ * h - branchU z * hinv
  · simp [PowerSeries.constantCoeff_inv]

@[simp] theorem branchU_const (l : ℤ_[3]) : branchU (mk (const l)) = C (red l) := by
  simp [BiSeries.branchU, const]

@[simp] theorem branchV_const (l : ℤ_[3]) : branchV (mk (const l)) = C (red l) := by
  simp [BiSeries.branchV, const]

/-- Order at least `n + 1` on both branches: in `(x) + 3𝔹`. -/
theorem exists_eq_mul_add_three {x w : CurveRing} {n : ℕ} (hn : 2 ≤ n) {p q r s : (ZMod 3)⟦X⟧}
    (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0) (hU : branchU x = X ^ n * p)
    (hV : branchV x = X ^ n * q) (hwU : branchU w = X ^ (n + 1) * r)
    (hwV : branchV w = X ^ (n + 1) * s) : ∃ α κ, w = α * x + 3 * κ := by
  obtain ⟨P, Q, k, -, -, hw⟩ := exists_eq_pow_add_pow (by omega) hwU hwV
  obtain ⟨a, m, -, ha⟩ := exists_pow_succ_eq_u hn hp hU hV
  obtain ⟨b, m', -, hb⟩ := exists_pow_succ_eq_v hn hq hU hV
  exact ⟨P * a + Q * b, P * m + Q * m' + k, by rw [hw, ha, hb]; ring⟩

/-- Order at least `n + 2` on both branches: in `z x 𝔹 + 3𝔹`. -/
theorem exists_eq_z_mul_add_three {x w : CurveRing} {n : ℕ} {p q r s : (ZMod 3)⟦X⟧}
    (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0) (hU : branchU x = X ^ n * p)
    (hV : branchV x = X ^ n * q) (hwU : branchU w = X ^ (n + 2) * r)
    (hwV : branchV w = X ^ (n + 2) * s) : ∃ β κ, w = z * x * β + 3 * κ := by
  obtain ⟨wU, hzU, hwU0⟩ := exists_branchU_z
  have hcU : constantCoeff (wU * p) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hwU0 hp
  obtain ⟨β, hβU, hβV⟩ := exists_branch_eq (X * r * (wU * p)⁻¹) (X * s * q⁻¹) (by simp)
  have hiU := PowerSeries.mul_inv_cancel (wU * p) hcU
  have hiV := PowerSeries.mul_inv_cancel q hq
  have h1 : branchU (w - z * x * β) = 0 := by
    rw [map_sub, map_mul, map_mul, hzU, hU, hβU, hwU]
    linear_combination (-(X ^ (n + 2) * r)) * hiU
  have h2 : branchV (w - z * x * β) = 0 := by
    rw [map_sub, map_mul, map_mul, branchV_z, hV, hβV, hwV]
    linear_combination (-(X ^ (n + 2) * s)) * hiV
  obtain ⟨k, hk⟩ := (branchU_eq_zero_and_branchV_eq_zero_iff _).1 ⟨h1, h2⟩
  exact ⟨β, k, by linear_combination hk⟩

/-! ### Reading the coefficient of `x₁'` on the branches -/

/-- If `3b = x (λ n₀ + z c) + Φ y a'`, with `x` of order exactly `n` and `y` of order at least
`k ≥ n`, then `λ ≡ 0` modulo 3, for `n₀ = 1` and for `n₀ = v`. -/
theorem red_eq_zero {x y b c a' n₀ : CurveRing} {l : ℤ_[3]} {n k : ℕ} (hnk : n ≤ k)
    {p q r s : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0)
    (hU : branchU x = X ^ n * p) (hV : branchV x = X ^ n * q) (hyU : branchU y = X ^ k * r)
    (hyV : branchV y = X ^ k * s) (hn₀ : n₀ = 1 ∨ n₀ = v)
    (h : 3 * b = x * (mk (const l) * n₀ + z * c) +
      (3 + 3 * (z * y) + (z * y) ^ 2) * y * a') : red l = 0 := by
  obtain ⟨wU, hzU, hwU0⟩ := exists_branchU_z
  obtain ⟨t, ht⟩ : ∃ t, 3 * k + 2 = n + 2 + t := ⟨3 * k - n, by omega⟩
  have eU := congrArg branchU h
  have eV := congrArg branchV h
  simp only [map_mul, map_add, map_pow, map_ofNat, three_eq_zero, zero_mul, zero_add,
    branchU_const, branchV_const] at eU eV
  rw [hzU, hU, hyU] at eU
  rw [branchV_z, hV, hyV] at eV
  have hX : ∀ {e : (ZMod 3)⟦X⟧}, X * e = 0 → e = 0 := fun h =>
    (mul_eq_zero.1 h).resolve_left X_ne_zero
  have hXn : ∀ {e : (ZMod 3)⟦X⟧}, X ^ n * e = 0 → e = 0 := fun h =>
    (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ X_ne_zero)
  have hpow : (X : (ZMod 3)⟦X⟧) ^ (3 * k + 2) = X ^ n * X * X * X ^ t := by
    rw [ht, pow_add, pow_succ, pow_succ]
  rcases hn₀ with rfl | rfl
  · rw [map_one, mul_one] at eU
    have e1 : X ^ n * (p * (C (red l) + X * wU * branchU c) +
        X * (X * X ^ t * wU ^ 2 * r ^ 3 * branchU a')) = 0 := by
      linear_combination -eU - (wU ^ 2 * r ^ 3 * branchU a') * hpow
    have := congrArg constantCoeff (hXn e1)
    simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero,
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hp
  · rw [branchU_v, mul_zero, zero_add] at eU
    rw [branchV_v] at eV
    have e1 : X ^ n * (X * (p * wU * branchU c + X * (X ^ t * wU ^ 2 * r ^ 3 * branchU a'))) =
        0 := by
      linear_combination -eU - (wU ^ 2 * r ^ 3 * branchU a') * hpow
    have hc := congrArg constantCoeff (hX (hXn e1))
    simp only [map_add, map_mul, constantCoeff_X, zero_mul, add_zero, map_zero] at hc
    have hc0 : constantCoeff (branchU c) = 0 :=
      (mul_eq_zero.1 hc).resolve_left (mul_ne_zero hp hwU0)
    have e2 : X ^ n * (X * (q * (C (red l) + branchV c) + X * (X ^ t * s ^ 3 * branchV a'))) =
        0 := by
      linear_combination -eV - (s ^ 3 * branchV a') * hpow
    have := congrArg constantCoeff (hX (hXn e2))
    simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero,
      map_zero] at this
    rw [← constantCoeff_branchU_eq_branchV, hc0, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hq

/-! ### The three conditions of a step -/

/-- `Φ = 3 + 3x₂ + x₂²` for `x₂ = z y`. -/
noncomputable abbrev phi (y : CurveRing) : CurveRing := 3 + 3 * (z * y) + (z * y) ^ 2

theorem branch_z_mul {y : CurveRing} {k : ℕ} {r s : (ZMod 3)⟦X⟧} (hyU : branchU y = X ^ k * r)
    (hyV : branchV y = X ^ k * s) :
    ∃ r' s', branchU (z * y) = X ^ (k + 1) * r' ∧ branchV (z * y) = X ^ (k + 1) * s' := by
  obtain ⟨wU, hzU, -⟩ := exists_branchU_z
  exact ⟨wU * r, s, by rw [map_mul, hzU, hyU]; ring, by rw [map_mul, branchV_z, hyV]; ring⟩

/-- Proposition 1 for the pair `x, y` (`x` of order exactly `n ≥ 2`, `y` of order `k ≥ n + 2`):
`3y ∈ (x, Φy)`, and `(x, Φy) : 3 = (x, y)`. -/
theorem colon_phi {x y : CurveRing} {n k : ℕ} (hn : 2 ≤ n) (hk : n + 2 ≤ k)
    {p q r s : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0)
    (hU : branchU x = X ^ n * p) (hV : branchV x = X ^ n * q) (hyU : branchU y = X ^ k * r)
    (hyV : branchV y = X ^ k * s) (hI : maximalIdeal CurveRing ≤ (Ideal.span {x, y}).radical) :
    (Ideal.span {x, phi y * y}).colon ({3} : Set CurveRing) = Ideal.span {x, y} := by
  obtain ⟨r', s', h₂U, h₂V⟩ := branch_z_mul hyU hyV
  exact (colon_three_eq hn (by omega) (by omega) hp hq hU hV h₂U h₂V hI).2.2

theorem exists_three_mul_eq {x y : CurveRing}
    (hc : (Ideal.span {x, phi y * y}).colon ({3} : Set CurveRing) = Ideal.span {x, y})
    {d : CurveRing} (hd : d ∈ Ideal.span {x, y}) : ∃ β β', 3 * d = β * x + β' * (phi y * y) := by
  rw [← hc, Submodule.mem_colon] at hd
  obtain ⟨β, β', h⟩ := Ideal.mem_span_pair.1 (by simpa [smul_eq_mul] using hd 3 rfl)
  exact ⟨β, β', by linear_combination -h⟩

/-- **(a) The colon** `(I_(L') N : 3) = I_L N`, in `N`. -/
theorem mem_pairSub_of_three_mul_mem {x y : CurveRing} {n k : ℕ} (hn : 2 ≤ n) (hk : n + 2 ≤ k)
    {p q r s : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0)
    (hU : branchU x = X ^ n * p) (hV : branchV x = X ^ n * q) (hyU : branchU y = X ^ k * r)
    (hyV : branchV y = X ^ k * s) (hI : maximalIdeal CurveRing ≤ (Ideal.span {x, y}).radical)
    {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) {w : CurveRing}
    (h : 3 * w ∈ pairSub n₀ x (phi y * y)) : w ∈ pairSub n₀ x y := by
  have hc := colon_phi hn hk hp hq hU hV hyU hyV hI
  obtain ⟨a, ha, a', ha', he⟩ := h
  -- `w = b z`
  have hwz : w ∈ Ideal.span {z} := by
    refine (isPrime_span_z.mem_or_mem ?_).resolve_left three_notMem_span_z
    rw [he]
    exact Ideal.mem_span_singleton'.2 ⟨x * a + phi y * y * a', by ring⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hwz
  have hb : 3 * b = x * a + phi y * y * a' :=
    mul_right_cancel₀ z_ne_zero (by linear_combination he)
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub ha
  obtain ⟨l', c', rfl⟩ := exists_eq_of_mem_lineSub ha'
  -- the coefficient of `x` is divisible by 3
  obtain ⟨μ, rfl⟩ := exists_eq_three_mul (red_eq_zero (by omega) hp hq hU hV hyU hyV hn₀ hb)
  set M := mk (const μ)
  set Λ := mk (const l')
  have hM : mk (const (3 * μ)) = 3 * M := by simp only [M, const, map_mul, map_ofNat]
  rw [hM] at hb
  -- `b − μ n₀ x − λ' n₀ y = d z`
  have h3 : 3 * (b - M * n₀ * x - Λ * n₀ * y) ∈ Ideal.span {z} :=
    Ideal.mem_span_singleton'.2
      ⟨x * c + 3 * Λ * n₀ * y ^ 2 + Λ * n₀ * z * y ^ 3 + phi y * y * c', by
        simp only [phi] at hb ⊢; linear_combination -hb⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1
    ((isPrime_span_z.mem_or_mem h3).resolve_left three_notMem_span_z)
  have hd3 : 3 * d = x * c + 3 * Λ * n₀ * y ^ 2 + Λ * n₀ * z * y ^ 3 + phi y * y * c' := by
    refine mul_right_cancel₀ z_ne_zero ?_
    simp only [phi] at hb ⊢
    linear_combination 3 * hd + hb
  -- `n₀ z y² = α x + 3κ`, by orders
  obtain ⟨wU, hzU, -⟩ := exists_branchU_z
  obtain ⟨t, ht⟩ : ∃ t, 2 * k + 1 = n + 1 + t := ⟨2 * k - n, by omega⟩
  have hpow : (X : (ZMod 3)⟦X⟧) ^ (2 * k + 1) = X ^ (n + 1) * X ^ t := by rw [ht, pow_add]
  obtain ⟨α, κ, hακ⟩ := exists_eq_mul_add_three (w := n₀ * z * y ^ 2) hn hp hq hU hV
    (r := branchU n₀ * wU * X ^ t * r ^ 2) (s := branchV n₀ * X ^ t * s ^ 2)
    (by rw [map_mul, map_mul, map_pow, hzU, hyU]; linear_combination (branchU n₀ * wU * r ^ 2) * hpow)
    (by rw [map_mul, map_mul, map_pow, branchV_z, hyV]; linear_combination (branchV n₀ * s ^ 2) * hpow)
  -- so `3 (d − λ' n₀ y² − λ' κ y) ∈ (x, Φy)`, and `d ∈ (x, y)`
  obtain ⟨β, β', hβ⟩ := exists_three_mul_eq hc (Ideal.subset_span (by simp) : y ∈ Ideal.span {x, y})
  have hJ : d - Λ * n₀ * y ^ 2 - Λ * κ * y ∈ Ideal.span {x, y} := by
    rw [← hc, Submodule.mem_colon]
    rintro _ rfl
    rw [smul_eq_mul, Ideal.mem_span_pair]
    refine ⟨c + Λ * α * y, c', ?_⟩
    linear_combination -hd3 - (Λ * y) * hακ
  have hdI : d ∈ Ideal.span {x, y} := by
    have h1 : Λ * n₀ * y ^ 2 ∈ Ideal.span {x, y} :=
      Ideal.mul_mem_left _ (Λ * n₀ * y) (Ideal.subset_span (by simp) : y ∈ Ideal.span {x, y})
        |> fun h => by rw [pow_two, ← mul_assoc]; exact h
    have h2 : Λ * κ * y ∈ Ideal.span {x, y} :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have := Ideal.add_mem _ (Ideal.add_mem _ hJ h1) h2
    convert this using 1; ring
  obtain ⟨e, e', he'⟩ := Ideal.mem_span_pair.1 hdI
  refine ⟨M * n₀ + z * e, const_mul_add_mem_lineSub n₀ μ e,
    Λ * n₀ + z * e', const_mul_add_mem_lineSub n₀ l' e', ?_⟩
  linear_combination -z * hd - z ^ 2 * he'

/-- **(b) The kernel is divisible by 3**: `I_L N ⊂ 3N + I_(L') N`. -/
theorem exists_sub_three_mem_pairSub {x y : CurveRing} {n k : ℕ} (hk : n + 2 ≤ k)
    {p q r s : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0)
    (hU : branchU x = X ^ n * p) (hV : branchV x = X ^ n * q) (hyU : branchU y = X ^ k * r)
    (hyV : branchV y = X ^ k * s) {n₀ w : CurveRing} (hw : w ∈ pairSub n₀ x y) :
    ∃ t ∈ lineSub n₀, w - 3 * t ∈ pairSub n₀ x (phi y * y) := by
  obtain ⟨a, ha, a', ha', rfl⟩ := hw
  obtain ⟨e, he⟩ : ∃ e, k = n + 2 + e := ⟨k - (n + 2), by omega⟩
  obtain ⟨β, κ, hβ⟩ := exists_eq_z_mul_add_three (w := y) hp hq hU hV
    (r := X ^ e * r) (s := X ^ e * s) (by rw [hyU, he, pow_add]; ring)
    (by rw [hyV, he, pow_add]; ring)
  refine ⟨z * (κ * a'), z_mul_mem_lineSub _ _, a + z * (β * a'), add_z_mul_mem_lineSub _ ha, 0,
    (lineSub n₀).zero_mem, ?_⟩
  rw [hβ]; ring

/-- **(c) Proposition 2**: `3 I_L N ⊂ I_(L') N`. -/
theorem three_mul_mem_pairSub {x y : CurveRing} {n k : ℕ} (hn : 2 ≤ n) (hk : n + 2 ≤ k)
    {p q r s : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0)
    (hU : branchU x = X ^ n * p) (hV : branchV x = X ^ n * q) (hyU : branchU y = X ^ k * r)
    (hyV : branchV y = X ^ k * s) (hI : maximalIdeal CurveRing ≤ (Ideal.span {x, y}).radical)
    {n₀ w : CurveRing} (hw : w ∈ pairSub n₀ x y) : 3 * w ∈ pairSub n₀ x (phi y * y) := by
  have hc := colon_phi hn hk hp hq hU hV hyU hyV hI
  obtain ⟨β, β', hβ⟩ := exists_three_mul_eq hc (Ideal.subset_span (by simp) : y ∈ Ideal.span {x, y})
  obtain ⟨r', s', h₂U, h₂V⟩ := branch_z_mul hyU hyV
  obtain ⟨j, β₀, hβ₀, hj⟩ := exists_sq_eq hn (by omega) (by omega) hp hq hU hV h₂U h₂V
  have hjU := branch_j branchU (by omega) hp hj hU h₂U
  have hjV := branch_j branchV (by omega) hq hj hV h₂V
  have he : 2 * (k + 1) - n = 2 + (2 * (k + 1) - n - 2) := by omega
  rw [he, pow_add, mul_assoc] at hjU hjV
  obtain ⟨t, ht⟩ := exists_sub_of_order_two hjU hjV
  have ht' : j * n₀ - 3 * (t * n₀) ∈ Ideal.span {z} := by
    have := Ideal.mul_mem_right n₀ _ ht
    convert this using 1; ring
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_mul_eq_of_mem hβ₀ hj ht'
  obtain ⟨a, ha, a', ha', rfl⟩ := hw
  obtain ⟨l', c', rfl⟩ := exists_eq_of_mem_lineSub ha'
  have hA' : mk (const l') * A ∈ lineSub n₀ :=
    mem_lineSub_of_mem_span (Ideal.mul_mem_left _ _ hA)
  have hB' : mk (const l') * B ∈ lineSub n₀ :=
    const_mul_mem_lineSub l' (mem_lineSub_of_sub_mem hB)
  have h3a : 3 * a ∈ lineSub n₀ := by simpa [nsmul_eq_mul] using (lineSub n₀).nsmul_mem ha 3
  refine ⟨3 * a + mk (const l') * A + z * (β * c'), add_z_mul_mem_lineSub _
      ((lineSub n₀).add_mem h3a hA'),
    mk (const l') * B + z * (β' * c'), add_z_mul_mem_lineSub _ hB', ?_⟩
  simp only [phi] at hβ hAB ⊢
  linear_combination (z * mk (const l')) * hAB + (z * z * c') * hβ

/-! ### The step for the quotients -/

theorem levelSub_mono (n₀ : CurveRing) {L' L : AddSubgroup (ℤ × ℤ)} (h : L' ≤ L) :
    levelSub n₀ L' ≤ levelSub n₀ L := by
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨e, he, a, ha, rfl⟩
  exact ⟨e, h he, a, ha, rfl⟩

/-- `Q_L(N) = N / I_L N`. -/
abbrev Quot (n₀ : CurveRing) (L : AddSubgroup (ℤ × ℤ)) : Type :=
  ↥(lineSub n₀) ⧸ (levelSub n₀ L).addSubgroupOf (lineSub n₀)

theorem addSubgroupOf_levelSub_mono (n₀ : CurveRing) {L' L : AddSubgroup (ℤ × ℤ)} (h : L' ≤ L) :
    (levelSub n₀ L').addSubgroupOf (lineSub n₀) ≤ (levelSub n₀ L).addSubgroupOf (lineSub n₀) :=
  fun _ hx => AddSubgroup.mem_addSubgroupOf.2 (levelSub_mono n₀ h (AddSubgroup.mem_addSubgroupOf.1 hx))

/-- The map `Q_(L')(N) → Q_L(N)`, for `L' ≤ L`. -/
noncomputable abbrev quotMap (n₀ : CurveRing) {L' L : AddSubgroup (ℤ × ℤ)} (h : L' ≤ L) :
    Quot n₀ L' →+ Quot n₀ L :=
  AddSubgroup.quotientMap (addSubgroupOf_levelSub_mono n₀ h)

theorem closure_pair_three_le (f₁ f₂ : ℤ × ℤ) :
    AddSubgroup.closure {f₁, 3 • f₂} ≤ AddSubgroup.closure ({f₁, f₂} : Set (ℤ × ℤ)) := by
  rw [AddSubgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact AddSubgroup.subset_closure (by simp)
  · exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) 3

/-- **Proposition 3** (pairs §3), in the form `SandpileH2Chain.lean` uses: for a step
`L' = ⟨f₁, 3f₂⟩ ⊂ L = ⟨f₁, f₂⟩` with `v(f₁) ≥ 2`, `d_(v(f₁)) + 2 ≤ d_(v(f₂))` and `I'_L`
primary, the map `Q_(L')(N) → Q_L(N)` is onto with kernel `Q_(L')(N)[3]`, and both sides have
as many elements killed by 3; for the notes (`n₀ = 1`) and the triads (`n₀ = v`). -/
theorem step_quotient {f₁ f₂ : ℤ × ℤ} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hv : 2 ≤ eisensteinVal f₁.1 f₁.2)
    (hd : branchOrder (eisensteinVal f₁.1 f₁.2) + 2 ≤ branchOrder (eisensteinVal f₂.1 f₂.2))
    (hI : maximalIdeal CurveRing ≤ (Ideal.span {xp f₁, xp f₂}).radical)
    {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) :
    Function.Surjective (quotMap n₀ (closure_pair_three_le f₁ f₂)) ∧
      (quotMap n₀ (closure_pair_three_le f₁ f₂)).ker =
        AddSubgroup.torsionBy (Quot n₀ (AddSubgroup.closure {f₁, 3 • f₂})) ((3 : ℕ) : ℤ) ∧
      Nat.card (AddSubgroup.torsionBy (Quot n₀ (AddSubgroup.closure {f₁, 3 • f₂})) ((3 : ℕ) : ℤ)) =
        Nat.card (AddSubgroup.torsionBy (Quot n₀ (AddSubgroup.closure {f₁, f₂})) ((3 : ℕ) : ℤ)) := by
  obtain ⟨p, q, hp, hq, hU, hV⟩ := branch_xp hf₁
  obtain ⟨r, s, -, -, hyU, hyV⟩ := branch_xp hf₂
  have h3 : 3 ≤ branchOrder (eisensteinVal f₁.1 f₁.2) := (branchOrder_mono hv).trans' (by decide)
  have hn : 2 ≤ branchOrder (eisensteinVal f₁.1 f₁.2) - 1 := by omega
  have hk : branchOrder (eisensteinVal f₁.1 f₁.2) - 1 + 2 ≤
      branchOrder (eisensteinVal f₂.1 f₂.2) - 1 := by omega
  have hA (w : ↥(lineSub n₀)) : w ∈ (levelSub n₀ (AddSubgroup.closure {f₁, f₂})).addSubgroupOf
      (lineSub n₀) ↔ (w : CurveRing) ∈ pairSub n₀ (xp f₁) (xp f₂) := by
    rw [AddSubgroup.mem_addSubgroupOf, levelSub_closure_pair]
  have hA' (w : ↥(lineSub n₀)) : w ∈ (levelSub n₀ (AddSubgroup.closure {f₁, 3 • f₂})).addSubgroupOf
      (lineSub n₀) ↔ (w : CurveRing) ∈ pairSub n₀ (xp f₁) (phi (xp f₂) * xp f₂) := by
    rw [AddSubgroup.mem_addSubgroupOf, levelSub_closure_pair, xp_three_mul]
  have hc3 (w : ↥(lineSub n₀)) : ((3 • w : ↥(lineSub n₀)) : CurveRing) = 3 * (w : CurveRing) := by
    simp [nsmul_eq_mul]
  have h3A : ∀ w ∈ (levelSub n₀ (AddSubgroup.closure {f₁, f₂})).addSubgroupOf (lineSub n₀),
      3 • w ∈ (levelSub n₀ (AddSubgroup.closure {f₁, 3 • f₂})).addSubgroupOf (lineSub n₀) := by
    intro w hw
    rw [hA', hc3]
    exact three_mul_mem_pairSub hn hk hp hq hU hV hyU hyV hI ((hA w).1 hw)
  have hcolon : ∀ w : ↥(lineSub n₀),
      3 • w ∈ (levelSub n₀ (AddSubgroup.closure {f₁, 3 • f₂})).addSubgroupOf (lineSub n₀) →
        w ∈ (levelSub n₀ (AddSubgroup.closure {f₁, f₂})).addSubgroupOf (lineSub n₀) := by
    intro w hw
    rw [hA', hc3] at hw
    exact (hA w).2 (mem_pairSub_of_three_mul_mem hn hk hp hq hU hV hyU hyV hI hn₀ hw)
  have hdiv : ∀ w ∈ (levelSub n₀ (AddSubgroup.closure {f₁, f₂})).addSubgroupOf (lineSub n₀),
      ∃ x, w - 3 • x ∈ (levelSub n₀ (AddSubgroup.closure {f₁, 3 • f₂})).addSubgroupOf
        (lineSub n₀) := by
    intro w hw
    obtain ⟨t, ht, h⟩ := exists_sub_three_mem_pairSub hk hp hq hU hV hyU hyV ((hA w).1 hw)
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [hA']
    simpa [nsmul_eq_mul] using h
  exact ⟨AddSubgroup.quotientMap_surjective _,
    AddSubgroup.ker_map_eq_torsionBy _ h3A hcolon,
    AddSubgroup.card_torsionBy_quotient_eq
      (addSubgroupOf_levelSub_mono n₀ (closure_pair_three_le f₁ f₂)) h3A hcolon hdiv⟩

end CurveRing

end Sandpile
