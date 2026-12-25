module

public import MusicConjectures.Chords.SandpileCurveLevels

/-!
# H₂, row E2: the steps for the notes and the triads

The notes' ring `𝔸` and the triads' module `M` sit in `𝔹` as the elements whose value at
`z = 0` lies on the line `ℤ₃·1`, resp. `ℤ₃·v̄`, of `O = 𝔹/z𝔹`
(`notes/problems/sandpile-h2-torus.md`, §4 and §4′; `Sandpile.CurveRing.lineSub n₀`, with
`n₀ = 1` and `n₀ = v`). Proposition 2 of `notes/problems/sandpile-h2-pairs.md` (§3) is the
inclusion `3 I_L N ⊂ I_(L') N` for a step: here, at a basis `f₁, f₂` of `L` with
`L' = ⟨f₁, 3f₂⟩`, every `3 x₂ b` (`b ∈ N`, `x_k = g^(f_k) − 1`) is `x₁ A + y₂ B` with
`A, B ∈ N`, `y₂ = g^(3f₂) − 1`.

* `Sandpile.CurveRing.isPrime_span_z`, `three_notMem_span_z`: `z` is a parameter of the regular
  local ring `𝔹` (it is in `𝔪`, not in `𝔪²`: its order on the branch `u = 0` is one), so
  `O = 𝔹/z𝔹` is a domain, and `3 ≠ 0` in it.
* `Sandpile.CurveRing.u_sq_sub_mem`, `v_sq_sub_mem`: in `O`, `ū² = 3ū − 3` and
  `v̄² = 3(8 − 4ū)`; so `u², v² ∈ (3, z)`.
* `Sandpile.CurveRing.exists_mul_eq_of_mem`: **the criterion** (pairs §3, torus §4, §4′), the
  direction used: with `x₂² = j x₁' + 3β`, if `j n̄₀ ∈ 3O` then `3 x₂' n₀ = x₁' A + y₂' B` with
  `Ā = 0` and `B̄ = n̄₀`. The note's `s̄ = ε̄⁻¹ j̄₁ n̄₀ / 3` is `e t` here, `j n̄₀ = 3t`.
* `Sandpile.CurveRing.step_xp`: **Proposition 2 at a basis**: the step for the triads whenever
  Proposition 1 applies (`d_(v(f₁)) ≤ 2d_(v(f₂))`: then `j ∈ 𝔪` and `j v̄ ∈ 3O`), and for the
  notes when `d_(v(f₁)) < 2d_(v(f₂))` (then `j` has order at least 2 on both branches, so
  `j ∈ (u², v²) + 3𝔹` and `j̄ ∈ 3O`).
* `Sandpile.CurveRing.step_level_modules`: along the levels `π^aO`, the triads' step at every
  `a ≥ 1` and the notes' step at odd `a`. The converse (no notes' step when `d_(v(f₁)) =
  2d_(v(f₂))`) is not needed for the counts of E3 and is not formalised.

Ours.
-/

@[expose] public section

open PowerSeries IsLocalRing

namespace Sandpile

namespace CurveRing

theorem z_mem : z ∈ maximalIdeal CurveRing := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, constantCoeff_branchU_eq_branchV,
    branchV_z]
  simp

theorem z_notMem_sq : z ∉ maximalIdeal CurveRing ^ 2 := by
  intro h
  have hle : maximalIdeal CurveRing ≤ (Ideal.span {(X : (ZMod 3)⟦X⟧)}).comap branchV := by
    rw [maximalIdeal_eq, Ideal.span_le]
    intro r hr
    rcases hr with rfl | rfl
    · rw [SetLike.mem_coe, Ideal.mem_comap, branchV_u]; exact zero_mem _
    · rw [SetLike.mem_coe, Ideal.mem_comap, branchV_v]; exact Ideal.mem_span_singleton_self _
  have h2 : maximalIdeal CurveRing ^ 2 ≤ (Ideal.span {(X : (ZMod 3)⟦X⟧) ^ 2}).comap branchV := by
    rw [pow_two]
    refine (Ideal.mul_mono hle hle).trans ((Ideal.le_comap_mul branchV).trans (Ideal.comap_mono ?_))
    rw [Ideal.span_singleton_mul_span_singleton, pow_two]
  have := h2 h
  rw [Ideal.mem_comap, branchV_z, Ideal.mem_span_singleton, X_pow_dvd_iff] at this
  have h1 := this 1 (by norm_num)
  simp at h1

/-- **`z` is a parameter**: `(z)` is prime, so `O = 𝔹/z𝔹` is a domain. -/
theorem isPrime_span_z : (Ideal.span {z}).IsPrime :=
  TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq z_mem z_notMem_sq

theorem u_notMem_span_z : u ∉ Ideal.span {z} := by
  intro h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h
  have hV := congrArg branchV hw
  rw [map_mul, branchV_z, branchV_u] at hV
  have hw0 : branchV w = 0 := by
    rcases mul_eq_zero.1 hV with h | h
    · exact h
    · exact absurd h X_ne_zero
  have hc : constantCoeff (branchU w) = 0 := by
    rw [constantCoeff_branchU_eq_branchV, hw0, map_zero]
  have hU := congrArg branchU hw
  rw [map_mul, branchU_u] at hU
  have h2 : X * (1 - X) = -X * branchU w := by
    rw [← branchU_z_mul, ← hU]; ring
  have h3 : X * ((1 - X) + branchU w) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact X_ne_zero h
  · have := congrArg constantCoeff h
    simp [hc] at this

theorem v_notMem_span_z : v ∉ Ideal.span {z} := by
  intro h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h
  have hU := congrArg branchU hw
  rw [map_mul, branchU_v] at hU
  have hz0 : branchU z ≠ 0 := by
    intro h0
    have := branchU_z_mul
    rw [h0, zero_mul] at this
    exact X_ne_zero (neg_eq_zero.1 this.symm)
  have hw0 : branchU w = 0 := by
    rcases mul_eq_zero.1 hU with h | h
    · exact h
    · exact absurd h hz0
  have hc : constantCoeff (branchV w) = 0 := by
    rw [← constantCoeff_branchU_eq_branchV, hw0, map_zero]
  have hV := congrArg branchV hw
  rw [map_mul, branchV_v, branchV_z] at hV
  have h3 : X * (branchV w - 1) = 0 := by linear_combination hV
  rcases mul_eq_zero.1 h3 with h | h
  · exact X_ne_zero h
  · have := congrArg constantCoeff h
    simp [hc] at this

/-- `3 ≠ 0` in `O = 𝔹/z𝔹`. -/
theorem three_notMem_span_z : (3 : CurveRing) ∉ Ideal.span {z} := by
  intro h
  rw [three_eq] at h
  rcases isPrime_span_z.mem_or_mem h with h | h
  · exact u_notMem_span_z h
  · rcases isPrime_span_z.mem_or_mem h with h | h
    · exact v_notMem_span_z h
    · exact isPrime_span_z.ne_top (Ideal.eq_top_of_isUnit_mem _ h (Units.isUnit _))

/-- `2⁻¹` in `𝔹`. -/
noncomputable abbrev i2 : CurveRing := (isUnit_two'.unit⁻¹ : CurveRingˣ)

theorem two_mul_i2 : 2 * i2 = 1 := isUnit_two'.mul_val_inv

/-- In `O`, `ū² = 3ū − 3`. -/
theorem u_sq_sub_mem : u ^ 2 - (3 * u - 3) ∈ Ideal.span {z} := by
  have hz := z_mul_one_sub_u
  have huv := u_mul_v
  have hi := two_mul_i2
  refine Ideal.mem_span_singleton'.2 ⟨i2 * u * (1 - u), ?_⟩
  linear_combination (i2 * u) * hz + i2 * huv + (u ^ 2 - 3 * u + 3) * hi

/-- In `O`, `v̄² = 3(8 − 4ū)`. -/
theorem v_sq_sub_mem : v ^ 2 - 3 * (8 - 4 * u) ∈ Ideal.span {z} := by
  have hz := z_mul_one_sub_u
  have huv := u_mul_v
  have hu := u_sq_sub_mem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hu
  refine Ideal.mem_span_singleton'.2 ⟨4 * c + (12 - 4 * u + z * (1 - u)) * (1 - u), ?_⟩
  linear_combination (v + z * (1 - u) - 2 * u + 6) * hz + 4 * hc

/-- The elements whose value at `z = 0` lies on the line `ℤ₃ n̄₀`: `𝔸` for `n₀ = 1`, `M` for
`n₀ = v`. -/
noncomputable def lineSub (n₀ : CurveRing) : AddSubgroup CurveRing where
  carrier := {b | ∃ l : ℤ_[3], b - mk (const l) * n₀ ∈ Ideal.span {z}}
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨m, hm⟩
    refine ⟨l + m, ?_⟩
    have := Ideal.add_mem _ hl hm
    convert this using 1
    simp only [const, map_add]; ring
  zero_mem' := ⟨0, by simp [const]⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨-l, ?_⟩
    have := (Ideal.neg_mem_iff _).2 hl
    convert this using 1
    simp only [const, map_neg]; ring

theorem mem_lineSub {n₀ b : CurveRing} :
    b ∈ lineSub n₀ ↔ ∃ l : ℤ_[3], b - mk (const l) * n₀ ∈ Ideal.span {z} := Iff.rfl

theorem mem_lineSub_of_mem_span {n₀ b : CurveRing} (h : b ∈ Ideal.span {z}) : b ∈ lineSub n₀ :=
  (mem_lineSub).2 ⟨0, by simpa [const] using h⟩

theorem const_mul_mem_lineSub {n₀ b : CurveRing} (l : ℤ_[3]) (h : b ∈ lineSub n₀) :
    mk (const l) * b ∈ lineSub n₀ := by
  obtain ⟨m, hm⟩ := (mem_lineSub).1 h
  refine (mem_lineSub).2 ⟨l * m, ?_⟩
  have := Ideal.mul_mem_left _ (mk (const l)) hm
  convert this using 1
  simp only [const, map_mul]; ring

/-- **The criterion**, in the direction used (pairs §3): with `x₂ = z x₂'`, `x₂² = j x₁' + 3β`
(`β ∈ 𝔪`) and `Φ = 3 + 3x₂ + x₂²`, if `j n₀ ≡ 3t` modulo `z`, then
`3 x₂' n₀ = x₁' A + (Φ x₂') B` with `A ≡ 0` and `B ≡ n₀` modulo `z`. -/
theorem exists_mul_eq_of_mem {x₁' x₂' j β n₀ t : CurveRing} (hβ : β ∈ maximalIdeal CurveRing)
    (hj : (z * x₂') ^ 2 = j * x₁' + 3 * β) (ht : j * n₀ - 3 * t ∈ Ideal.span {z}) :
    ∃ A B, A ∈ Ideal.span {z} ∧ B - n₀ ∈ Ideal.span {z} ∧
      3 * x₂' * n₀ = x₁' * A + ((3 + 3 * (z * x₂') + (z * x₂') ^ 2) * x₂') * B := by
  have hx₂ : z * x₂' ∈ maximalIdeal CurveRing := Ideal.mul_mem_right _ _ z_mem
  have hε : IsUnit (1 + z * x₂' + β) := by
    by_contra hne
    have h1 : 1 + z * x₂' + β ∈ maximalIdeal CurveRing := hne
    have : (1 : CurveRing) ∈ maximalIdeal CurveRing := by
      have := Ideal.sub_mem _ h1 (Ideal.add_mem _ hx₂ hβ)
      convert this using 1; ring
    exact (maximalIdeal.isMaximal CurveRing).ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨e, he⟩ := hε.exists_left_inv
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ht
  -- `β n₀ + t x₁' ≡ 0` modulo `z`: three times it is.
  have h3 : 3 * (β * n₀ + t * x₁') ∈ Ideal.span {z} := by
    refine Ideal.mem_span_singleton'.2 ⟨z * x₂' ^ 2 * n₀ - c * x₁', ?_⟩
    linear_combination n₀ * hj - x₁' * hc
  have hβt : β * n₀ + t * x₁' ∈ Ideal.span {z} :=
    (isPrime_span_z.mem_or_mem h3).resolve_left three_notMem_span_z
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hβt
  refine ⟨-(e * j * x₂' * n₀) + e * t * ((3 + 3 * (z * x₂') + (z * x₂') ^ 2) * x₂'),
    e * n₀ - e * t * x₁',
    Ideal.mem_span_singleton'.2 ⟨-(e * x₂' * c) + e * t * (3 * x₂' ^ 2 + z * x₂' ^ 3), ?_⟩,
    Ideal.mem_span_singleton'.2 ⟨-(e * (x₂' * n₀ + d)), ?_⟩, ?_⟩
  · linear_combination (-(e * x₂')) * hc
  · linear_combination (-e) * hd + (-n₀) * he
  · linear_combination (-(e * x₂' * n₀)) * hj + (-(3 * x₂' * n₀)) * he

/-- On a branch, `x₂² = j x₁ + 3β` gives the order of `j`: `2δ − n`. -/
theorem branch_j (f : CurveRing →+* (ZMod 3)⟦X⟧) {x₁ x₂ j β : CurveRing} {n δ : ℕ}
    (hnδ : n ≤ 2 * δ) {p r : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0)
    (hj : x₂ ^ 2 = j * x₁ + 3 * β) (hU : f x₁ = X ^ n * p) (h₂U : f x₂ = X ^ δ * r) :
    f j = X ^ (2 * δ - n) * (r ^ 2 * p⁻¹) := by
  have h := congrArg f hj
  rw [map_pow, map_add, map_mul, map_mul, map_ofNat, three_eq_zero, zero_mul, add_zero, hU,
    h₂U] at h
  have hpow : X ^ (2 * δ) = (X : (ZMod 3)⟦X⟧) ^ n * X ^ (2 * δ - n) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (X : (ZMod 3)⟦X⟧) ^ n * (f j * p - X ^ (2 * δ - n) * r ^ 2) = 0 := by
    linear_combination -h + (r ^ 2) * hpow
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (pow_ne_zero _ X_ne_zero)
  · have hinv := PowerSeries.mul_inv_cancel p hp
    linear_combination p⁻¹ * h - (f j) * hinv

/-- `𝔪 = (u, v)` meets the line `ℤ₃ v̄` in `3O`: `x v ≡ 3t` modulo `z` for `x ∈ 𝔪`. -/
theorem exists_mul_v_sub (x : CurveRing) (hx : x ∈ maximalIdeal CurveRing) :
    ∃ t, x * v - 3 * t ∈ Ideal.span {z} := by
  rw [maximalIdeal_eq, Ideal.mem_span_pair] at hx
  obtain ⟨a, b, rfl⟩ := hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 v_sq_sub_mem
  refine ⟨2 * a + b * (8 - 4 * u), Ideal.mem_span_singleton'.2 ⟨b * c, ?_⟩⟩
  linear_combination b * hc - a * u_mul_v

/-- An element of `(u², v²) + 3𝔹` is `≡ 3t` modulo `z` (`ū² = 3ū − 3`, `v̄² = 3(8 − 4ū)`). -/
theorem exists_sub_of_order_two {x : CurveRing} {r s : (ZMod 3)⟦X⟧}
    (hU : branchU x = X ^ 2 * r) (hV : branchV x = X ^ 2 * s) :
    ∃ t, x * 1 - 3 * t ∈ Ideal.span {z} := by
  obtain ⟨P, Q, k, -, -, rfl⟩ := exists_eq_pow_add_pow (by norm_num) hU hV
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 u_sq_sub_mem
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 v_sq_sub_mem
  refine ⟨P * (u - 1) + Q * (8 - 4 * u) + k, Ideal.mem_span_singleton'.2 ⟨P * c + Q * d, ?_⟩⟩
  linear_combination P * hc + Q * hd

/-- **Proposition 2** (pairs §3) **at a basis**: with `x_k = g^(f_k) − 1` and `L' = ⟨f₁, 3f₂⟩`,
`3 x₂' n₀ = x₁' A + y₂' B` with `Ā = 0` and `B̄ = n̄₀`, for the triads (`n₀ = v`) whenever
Proposition 1 applies (`d_(v(f₁)) ≤ 2 d_(v(f₂))`), and for the notes (`n₀ = 1`) when
`d_(v(f₁)) < 2 d_(v(f₂))`. -/
theorem step_xp {f₁ f₂ : ℤ × ℤ} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hv₂ : 2 ≤ eisensteinVal f₁.1 f₁.2) (hv₁ : 1 ≤ eisensteinVal f₂.1 f₂.2)
    (hd : branchOrder (eisensteinVal f₁.1 f₁.2) ≤ 2 * branchOrder (eisensteinVal f₂.1 f₂.2)) :
    (∃ A B, A ∈ Ideal.span {z} ∧ B - v ∈ Ideal.span {z} ∧
      3 * xp f₂ * v = xp f₁ * A + xp (3 • f₂) * B) ∧
    (branchOrder (eisensteinVal f₁.1 f₁.2) < 2 * branchOrder (eisensteinVal f₂.1 f₂.2) →
      ∃ A B, A ∈ Ideal.span {z} ∧ B - 1 ∈ Ideal.span {z} ∧
        3 * xp f₂ * 1 = xp f₁ * A + xp (3 • f₂) * B) := by
  obtain ⟨p, q, hp, hq, hU, hV⟩ := branch_xp hf₁
  obtain ⟨r, s, h₂U, h₂V⟩ := branch_gpow_sub_one hf₂
  set d₁ := branchOrder (eisensteinVal f₁.1 f₁.2)
  set d₂ := branchOrder (eisensteinVal f₂.1 f₂.2)
  have hn : 3 ≤ d₁ := (branchOrder_mono hv₂).trans' (by decide)
  have hδ : 2 ≤ d₂ := (branchOrder_mono hv₁).trans' (by decide)
  obtain ⟨j, β, hβ, hj⟩ := exists_sq_eq (by omega) hδ (by omega) hp hq hU hV h₂U h₂V
  have hjU := branch_j branchU (by omega) hp hj hU h₂U
  have hjV := branch_j branchV (by omega) hq hj hV h₂V
  rw [xp_three_mul]
  refine ⟨?_, fun hlt => ?_⟩
  · obtain ⟨t, ht⟩ := exists_mul_v_sub j (mem_maximalIdeal_of_branchU (by omega) hjU)
    exact exists_mul_eq_of_mem hβ hj ht
  · have he : 2 * d₂ - (d₁ - 1) = 2 + (2 * d₂ - (d₁ - 1) - 2) := by omega
    rw [he, pow_add, mul_assoc] at hjU hjV
    obtain ⟨t, ht⟩ := exists_sub_of_order_two hjU hjV
    exact exists_mul_eq_of_mem hβ hj ht


/-- **Proposition 2 along the levels** (torus §4, §4′): the step from `π^aO` to `π^(a+1)O`
(`a ≥ 1`) exists for the triads at every level, and for the notes when `a` is odd
(`d_(a+1) < 2d_a`; for `a` even, `d_(a+1) = 2d_a`). -/
theorem step_level_modules {a : ℕ} (ha : 1 ≤ a) :
    (∃ A B, A ∈ Ideal.span {z} ∧ B - v ∈ Ideal.span {z} ∧
      3 * xp (mulPiPow a (1, 0)) * v =
        xp (mulPiPow a (2, -1)) * A + xp (3 • mulPiPow a (1, 0)) * B) ∧
    (Odd a → ∃ A B, A ∈ Ideal.span {z} ∧ B - 1 ∈ Ideal.span {z} ∧
      3 * xp (mulPiPow a (1, 0)) * 1 =
        xp (mulPiPow a (2, -1)) * A + xp (3 • mulPiPow a (1, 0)) * B) := by
  have h₁ : mulPiPow a (2, -1) ≠ 0 := fun h =>
    by have := mulPiPow_injective a (h.trans (map_zero _).symm); simp at this
  have h₂ : mulPiPow a (1, 0) ≠ 0 := fun h =>
    by have := mulPiPow_injective a (h.trans (map_zero _).symm); simp at this
  have hv₁ := eisensteinVal_mulPiPow a (e := (2, -1)) (by simp)
  have hv₂ := eisensteinVal_mulPiPow a (e := (1, 0)) (by simp)
  simp only [eisensteinVal_two_neg_one, eisensteinVal_one_zero, zero_add] at hv₁ hv₂
  have hd : branchOrder (a + 1) ≤ 2 * branchOrder a := branchOrder_succ_le_two_mul a
  obtain ⟨h3, h1⟩ := step_xp h₁ h₂ (by omega) (by omega) (by rw [hv₁, hv₂, add_comm]; exact hd)
  refine ⟨h3, fun hodd => h1 ?_⟩
  rw [hv₁, hv₂, add_comm]
  obtain ⟨k, rfl⟩ := hodd
  have e1 : (2 * k + 1 + 1) = 2 * (k + 1) := by ring
  unfold branchOrder
  rw [e1]
  simp only [even_two_mul, ↓reduceIte, Nat.not_even_bit1]
  rw [show 2 * (k + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, pow_succ]
  have : 0 < 3 ^ k := by positivity
  omega

end CurveRing

end Sandpile
