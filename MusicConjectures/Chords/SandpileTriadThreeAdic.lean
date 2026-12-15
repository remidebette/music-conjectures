module

public import MusicConjectures.Chords.SandpileThreeAdic

/-!
# Theorem H for the triads over the 3-adic integers (Step 4)

The triads' cokernel over `ℤ₃[z]`, modulo `(1 + z)^N − 1 = z w` with `N = 3^a`, is
`ℤ₃ × Z/3^a × Z/3^(a+1) × Z/3^a` (`notes/problems/sandpile-conjecture-h.md`, Step 4). The note
proves it through the lattice `M = ℤ₃[z]/(z²) × O`; here the same fact is used in the form of a
factorization of the Laplacian's `2 × 2` symbol `L = [[3, −b*], [−b, 3 y^s]]`:

    G · L = diag(z², Q) · K,   G = [[1 + σ z, 1], [ε, 1]],

with `det G` and `det K` units modulo `z w` (their constant terms are 3-adic units, and modulo
the distinguished polynomial `z w` a polynomial with unit constant term is invertible, through
Weierstrass's `ℤ₃[z]/(z w) ≅ ℤ₃⟦z⟧/(z w)`). So the cokernel is that of `diag(z², Q)`:
`ℤ₃[z]/(z w, z²) × ℤ₃[z]/(z w, Q)`, which are `ℤ₃ × Z/3^a` and `O/π^(2a+1) = Z/3^(a+1) × Z/3^a`.

This file gives the two factors and the invertibility modulo `z w`.
-/

@[expose] public section

open Polynomial

namespace Sandpile

/-! ### Units modulo a distinguished polynomial -/

section Units

theorem X_isDistinguishedAt :
    (X : ℤ_[3][X]).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[3]) :=
  ⟨⟨fun {i} hi => by
      rw [natDegree_X] at hi
      rw [show i = 0 by omega, coeff_X_zero]
      exact Ideal.zero_mem _⟩, monic_X⟩

theorem X_mul_geomW_isDistinguishedAt (a : ℕ) :
    (X * geomW (3 ^ a)).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[3]) :=
  X_isDistinguishedAt.mul (geomW_isDistinguishedAt a)

/-- Modulo a distinguished polynomial, a polynomial whose constant term is a unit is
invertible. -/
theorem exists_mul_eq_one_mod {w : ℤ_[3][X]}
    (hw : w.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[3])) {f : ℤ_[3][X]}
    (hf : IsUnit (f.coeff 0)) : ∃ g, Ideal.Quotient.mk (Ideal.span {w}) (f * g) = 1 := by
  set e := hw.algEquivQuotient
  have he (r : ℤ_[3][X]) :
      e (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (r : PowerSeries ℤ_[3]) := rfl
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {w}) f) := by
    have h1 : IsUnit (Ideal.Quotient.mk (Ideal.span {(w : PowerSeries ℤ_[3])})
        (f : PowerSeries ℤ_[3])) :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by rwa [Polynomial.constantCoeff_coe])).map _
    rw [← he] at h1
    exact (isUnit_map_iff e _).mp h1
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨g, by rw [map_mul, hy]⟩

end Units

/-! ### The first factor: `ℤ₃[z]/(z w, z²) = ℤ₃ × Z/3^a` -/

section FactorA

theorem mem_span_geomW_X_iff (a : ℕ) (f : ℤ_[3][X]) :
    f ∈ Ideal.span {geomW (3 ^ a), X} ↔ PadicInt.toZModPow a (f.coeff 0) = 0 := by
  rw [toZModPow_eq_zero_iff]
  have hsplit (g : ℤ_[3][X]) : g = C (g.coeff 0) + X * (g /ₘ X) := by
    conv_lhs => rw [← modByMonic_add_div g X, modByMonic_X, ← coeff_zero_eq_eval_zero]
  constructor
  · intro h
    obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp h
    refine ⟨p.coeff 0, ?_⟩
    rw [coeff_add, mul_coeff_zero, mul_coeff_zero, geomW_coeff_zero, coeff_X_zero, mul_zero,
      add_zero]
    push_cast
    ring
  · rintro ⟨k, hk⟩
    have hW := hsplit (geomW (3 ^ a))
    rw [geomW_coeff_zero, Nat.cast_pow, Nat.cast_ofNat] at hW
    refine Ideal.mem_span_pair.mpr ⟨C k, f /ₘ X - C k * (geomW (3 ^ a) /ₘ X), ?_⟩
    conv_rhs => rw [hsplit f, hk]
    rw [C_mul]
    linear_combination C k * hW

/-- `f ↦ f(0) mod 3^a`. -/
noncomputable def constMod (a : ℕ) : ℤ_[3][X] →+ ZMod (3 ^ a) :=
  (PadicInt.toZModPow a).toAddMonoidHom.comp (lcoeff ℤ_[3] 0).toAddMonoidHom

theorem constMod_surjective (a : ℕ) : Function.Surjective (constMod a) := by
  intro x
  obtain ⟨k, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow a) x
  exact ⟨C k, by simp [constMod]⟩

/-- **The first factor**: `ℤ₃[z]/(z w, z²) ≅ ℤ₃ × Z/3^a`, by `f ↦ (f(0), f'(0) mod 3^a)`. -/
noncomputable def factorAEquiv (a : ℕ) :
    (ℤ_[3][X] ⧸ (Ideal.span {X * geomW (3 ^ a), X * X}).toAddSubgroup) ≃+
      ℤ_[3] × ZMod (3 ^ a) :=
  (splitXEquiv _ _).trans (AddEquiv.prodCongr (AddEquiv.refl _)
    ((QuotientAddGroup.quotientAddEquivOfEq (by
      ext f
      rw [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_ker, mem_span_geomW_X_iff]
      rfl)).trans (QuotientAddGroup.quotientKerEquivOfSurjective _ (constMod_surjective a))))

end FactorA

/-! ### The second factor: `ℤ₃[z]/(z w, Q) = O/π^(2a+1) = Z/3^(a+1) × Z/3^a` -/

section FactorO

variable (α β γ : ℤ_[3])

/-- `f ↦ (y₀ mod 3^(a+1), y₁ mod 3^a)` for `f(π) = y₀ + y₁ π`. -/
noncomputable def factorOPsi (a : ℕ) : ℤ_[3][X] →+ ZMod (3 ^ (a + 1)) × ZMod (3 ^ a) where
  toFun f := (PadicInt.toZModPow (a + 1) ((f %ₘ eisQ α β).coeff 0),
    PadicInt.toZModPow a ((f %ₘ eisQ α β).coeff 1))
  map_zero' := by simp
  map_add' f g := by simp [add_modByMonic]

variable {α β γ} in
theorem factorOPsi_ker (hβ : β = 2 + 3 * γ) (a : ℕ) (ha : 1 ≤ a) :
    (factorOPsi α β a).ker =
      (Ideal.span {X * geomW (3 ^ a), eisQ α β}).toAddSubgroup := by
  obtain ⟨ρ, hρ, hW⟩ := mk_geomW hβ a ha
  obtain ⟨ρ', hρ'⟩ := (isUnit_of_redO_ne_zero α β ρ (by rw [hρ]; decide)).exists_right_inv
  have hπ := root_sq_add α β
  set π := AdjoinRoot.root (eisQ α β)
  ext f
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
  simp only [factorOPsi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
    toZModPow_eq_zero_iff]
  constructor
  · rintro ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩
    obtain ⟨c, hc⟩ := (isUnit_of_toZMod_ne_zero (x := β) (by
      rw [toZMod_beta hβ]; decide)).exists_right_inv
    -- `3 k₀ + k₁ π = π m` with `m = (k₁ + 3 α m₁) + m₁ π`, `m₁ = −c k₀`
    have hc' : AdjoinRoot.of (eisQ α β) β * AdjoinRoot.of _ c = 1 := by
      rw [← map_mul, hc, map_one]
    obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective (ρ' * (AdjoinRoot.of (eisQ α β) k₁ -
      3 * AdjoinRoot.of _ α * AdjoinRoot.of _ c * AdjoinRoot.of _ k₀ -
      AdjoinRoot.of _ c * AdjoinRoot.of _ k₀ * π))
    have hmk : AdjoinRoot.mk (eisQ α β) (f - X * geomW (3 ^ a) * h) = 0 := by
      rw [map_sub, map_mul, map_mul, AdjoinRoot.mk_X, hW, hh, mk_eq_coords α β f, hk₀, hk₁]
      simp only [map_mul, map_pow, map_ofNat]
      linear_combination (3 ^ a * AdjoinRoot.of (eisQ α β) c * AdjoinRoot.of _ k₀) * hπ +
        (-(3 : AdjoinRoot (eisQ α β)) ^ a * π * (AdjoinRoot.of (eisQ α β) k₁ -
          3 * AdjoinRoot.of _ α * AdjoinRoot.of _ c * AdjoinRoot.of _ k₀ -
          AdjoinRoot.of _ c * AdjoinRoot.of _ k₀ * π)) * hρ' +
        (-3 * 3 ^ a * AdjoinRoot.of (eisQ α β) k₀) * hc'
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hmk
    exact Ideal.mem_span_pair.mpr ⟨h, q, by linear_combination -hq⟩
  · intro hf
    obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hf
    obtain ⟨z₀, z₁, hz⟩ := exists_coords α β (AdjoinRoot.mk _ p * ρ)
    have h := mk_eq_coords α β (p * (X * geomW (3 ^ a)) + q * eisQ α β)
    rw [map_add, map_mul, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero,
      AdjoinRoot.mk_X, hW] at h
    have h' : AdjoinRoot.of (eisQ α β) (3 ^ a * (-(3 * β * z₁))) +
        AdjoinRoot.of _ (3 ^ a * (z₀ - 3 * α * z₁)) * π =
        AdjoinRoot.of _ (((p * (X * geomW (3 ^ a)) + q * eisQ α β) %ₘ eisQ α β).coeff 0) +
        AdjoinRoot.of _ (((p * (X * geomW (3 ^ a)) + q * eisQ α β) %ₘ eisQ α β).coeff 1) * π := by
      rw [← h]
      simp only [map_mul, map_pow, map_ofNat, map_neg, map_sub]
      linear_combination (-(3 : AdjoinRoot (eisQ α β)) ^ a * AdjoinRoot.of _ z₁) * hπ -
        (3 : AdjoinRoot (eisQ α β)) ^ a * π * hz
    obtain ⟨e₀, e₁⟩ := coords_unique α β h'
    exact ⟨⟨-(β * z₁), by rw [← e₀]; ring⟩, ⟨z₀ - 3 * α * z₁, e₁.symm⟩⟩

theorem factorOPsi_surjective (a : ℕ) : Function.Surjective (factorOPsi α β a) := by
  rintro ⟨x, y⟩
  obtain ⟨k, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (a + 1)) x
  obtain ⟨k', rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow a) y
  refine ⟨C k + C k' * X, ?_⟩
  have hdeg : (C k + C k' * X).degree < (eisQ α β).degree := by
    rw [degree_eq_natDegree (eisQ_monic α β).ne_zero, eisQ_natDegree]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt degree_C_le (by decide))
      (lt_of_le_of_lt (degree_C_mul_X_le k') (by decide)))
  rw [factorOPsi, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    (modByMonic_eq_self_iff (eisQ_monic α β)).mpr hdeg]
  simp

variable {α β γ} in
/-- **The second factor**: `ℤ₃[z]/(z w, Q) ≅ Z/3^(a+1) × Z/3^a`. -/
noncomputable def factorOEquiv (hβ : β = 2 + 3 * γ) (a : ℕ) (ha : 1 ≤ a) :
    (ℤ_[3][X] ⧸ (Ideal.span {X * geomW (3 ^ a), eisQ α β}).toAddSubgroup) ≃+
      ZMod (3 ^ (a + 1)) × ZMod (3 ^ a) :=
  (QuotientAddGroup.quotientAddEquivOfEq (factorOPsi_ker hβ a ha).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (factorOPsi_surjective α β a))

end FactorO

/-! ### The triads' cokernel: `G · L = diag(z², Q) · K` -/

section TriadCore

variable {α β γ σ : ℤ_[3]} {b bh ys r R₁ : ℤ_[3][X]}

/-- The second row of `G`: `ε = 1 + σ z − (α z + β) r`, a lift of `b(π)/3`. -/
noncomputable def triadEps (α β σ : ℤ_[3]) (r : ℤ_[3][X]) : ℤ_[3][X] :=
  1 + C σ * X - (C α * X + C β) * r

/-- The relations of the triads' cokernel: the columns `(3, −b)` and `(−b*, 3 y^s)` of the
symbol, and `z w` times anything (`w = geomW (3^a)`). -/
noncomputable def triadSpan (a : ℕ) (b bh ys : ℤ_[3][X]) :
    Submodule ℤ_[3][X] (ℤ_[3][X] × ℤ_[3][X]) :=
  Submodule.span ℤ_[3][X] {(X * geomW (3 ^ a), 0), (0, X * geomW (3 ^ a)), (3, -b), (-bh, 3 * ys)}

/-- `Q` divides `f` once it divides `3 f`: `O` has no 3-torsion. -/
theorem eisQ_dvd_of_dvd_three_mul {f : ℤ_[3][X]} (h : eisQ α β ∣ 3 * f) : eisQ α β ∣ f := by
  have h0 : AdjoinRoot.mk (eisQ α β) (3 * f) = 0 := AdjoinRoot.mk_eq_zero.mpr h
  rw [map_mul, map_ofNat, mk_eq_coords α β f] at h0
  have h' : AdjoinRoot.of (eisQ α β) (3 * (f %ₘ eisQ α β).coeff 0) +
      AdjoinRoot.of _ (3 * (f %ₘ eisQ α β).coeff 1) * AdjoinRoot.root _ =
      AdjoinRoot.of _ 0 + AdjoinRoot.of _ 0 * AdjoinRoot.root _ := by
    simp only [map_mul, map_ofNat, map_zero, zero_mul, add_zero]
    linear_combination h0
  obtain ⟨e₀, e₁⟩ := coords_unique α β h'
  have h3 : (3 : ℤ_[3]) ≠ 0 := by norm_num
  have hm : f %ₘ eisQ α β = 0 := by
    have hdeg : (f %ₘ eisQ α β).degree ≤ 1 := by
      have := degree_modByMonic_lt f (eisQ_monic α β)
      rw [degree_eq_natDegree (eisQ_monic α β).ne_zero, eisQ_natDegree] at this
      exact Order.le_of_lt_succ this
    rw [eq_X_add_C_of_degree_le_one hdeg, (mul_eq_zero.mp e₀).resolve_left h3,
      (mul_eq_zero.mp e₁).resolve_left h3]
    simp
  exact (modByMonic_eq_zero_iff_dvd (eisQ_monic α β)).mp hm

/-- The map `f ↦ (G f mod (z w, z²), G f mod (z w, Q))`, `G = [[1 + σ z, 1], [ε, 1]]`. -/
noncomputable def triadPhi (α β σ : ℤ_[3]) (r : ℤ_[3][X]) (a : ℕ) :
    ℤ_[3][X] × ℤ_[3][X] →+
      (ℤ_[3][X] ⧸ (Ideal.span {X * geomW (3 ^ a), X * X}).toAddSubgroup) ×
        (ℤ_[3][X] ⧸ (Ideal.span {X * geomW (3 ^ a), eisQ α β}).toAddSubgroup) where
  toFun f := (QuotientAddGroup.mk ((1 + C σ * X) * f.1 + f.2),
    QuotientAddGroup.mk (triadEps α β σ r * f.1 + f.2))
  map_zero' := by simp
  map_add' f g := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, ← QuotientAddGroup.mk_add]
    congr 2 <;> ring

theorem triadPhi_eq_zero_iff {a : ℕ} {f : ℤ_[3][X] × ℤ_[3][X]} :
    triadPhi α β σ r a f = 0 ↔
      (1 + C σ * X) * f.1 + f.2 ∈ Ideal.span {X * geomW (3 ^ a), X * X} ∧
        triadEps α β σ r * f.1 + f.2 ∈ Ideal.span {X * geomW (3 ^ a), eisQ α β} := by
  simp only [triadPhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
    QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup]

theorem eisQ_eq : eisQ α β = X ^ 2 + 3 * C α * X + 3 * C β := by
  simp [eisQ, C_mul, map_ofNat]

/-- An inverse of `f` modulo `z w`, when `f(0)` is a 3-adic unit. -/
theorem exists_inv_mod_XW (a : ℕ) {f : ℤ_[3][X]} (hf : IsUnit (f.coeff 0)) :
    ∃ g s, f * g = 1 + X * geomW (3 ^ a) * s := by
  obtain ⟨g, hg⟩ := exists_mul_eq_one_mod (X_mul_geomW_isDistinguishedAt a) hf
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hg
  obtain ⟨s, hs⟩ := hg
  exact ⟨g, s, by linear_combination -hs⟩

theorem triadPhi_surjective (a : ℕ) (hr : IsUnit (r.coeff 0)) (hβu : IsUnit β) :
    Function.Surjective (triadPhi α β σ r a) := by
  obtain ⟨δ, s', hδ⟩ := exists_inv_mod_XW a (f := (C α * X + C β) * r)
    (by simpa [mul_coeff_zero] using hβu.mul hr)
  rintro ⟨x, y⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨(δ * (x - y), δ * (-(triadEps α β σ r) * x + (1 + C σ * X) * y)), ?_⟩
  simp only [triadPhi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq]
  constructor <;> rw [eq_comm, QuotientAddGroup.eq, Submodule.mem_toAddSubgroup]
  · exact Ideal.mem_span_pair.mpr ⟨x * s', 0, by simp only [triadEps]; linear_combination -x * hδ⟩
  · exact Ideal.mem_span_pair.mpr ⟨y * s', 0, by simp only [triadEps]; linear_combination -y * hδ⟩

theorem triadPhi_ker (a : ℕ) (hb : b = 3 + 3 * C σ * X + X ^ 2 * r) (hr : IsUnit (r.coeff 0))
    (hβu : IsUnit β) (hA : X ^ 2 ∣ 3 * ys - bh * (1 + C σ * X))
    (hdet : b * bh - 9 * ys = X ^ 2 * (eisQ α β * R₁)) (hR₁ : IsUnit (R₁.coeff 0)) :
    (triadPhi α β σ r a).ker = (triadSpan a b bh ys).toAddSubgroup := by
  have hεe : triadEps α β σ r = 1 + C σ * X - (C α * X + C β) * r := rfl
  rw [eisQ_eq] at hdet
  obtain ⟨kA, hkA⟩ := hA
  obtain ⟨kO, hkO⟩ : eisQ α β ∣ 3 * ys - bh * triadEps α β σ r := eisQ_dvd_of_dvd_three_mul
    ⟨bh * r - X ^ 2 * R₁, by rw [eisQ_eq, hεe]; linear_combination -hdet + bh * hb⟩
  rw [eisQ_eq, hεe] at hkO
  have hQ0 : (X ^ 2 + 3 * C α * X + 3 * C β : ℤ_[3][X]) ≠ 0 := by
    rw [← eisQ_eq]; exact (eisQ_monic α β).ne_zero
  have hdiff : kA - kO = -((C α * X + C β) * R₁) := by
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hQ0) ?_
    linear_combination (-(C α * X + C β)) * hdet + (bh * (C α * X + C β)) * hb -
      (X ^ 2 + 3 * C α * X + 3 * C β) * hkA + X ^ 2 * hkO
  obtain ⟨κ, s, hκ⟩ := exists_inv_mod_XW a (f := r * (kA - kO)) (by
    rw [hdiff, mul_coeff_zero]
    simpa [mul_coeff_zero] using hr.mul (hβu.mul hR₁).neg)
  obtain ⟨δ, s', hδ⟩ := exists_inv_mod_XW a (f := (C α * X + C β) * r)
    (by simpa [mul_coeff_zero] using hβu.mul hr)
  set XW := X * geomW (3 ^ a)
  ext f
  rw [AddMonoidHom.mem_ker, triadPhi_eq_zero_iff, Submodule.mem_toAddSubgroup, hεe, eisQ_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨p₁, u₁, h1⟩ := Ideal.mem_span_pair.mp h1
    obtain ⟨p₂, u₂, h2⟩ := Ideal.mem_span_pair.mp h2
    set lam := κ * (kO * u₁ - kA * u₂)
    set μ := κ * r * (u₁ - u₂)
    set g₁ := f.1 - 3 * lam + μ * bh
    set g₂ := f.2 + lam * b - 3 * μ * ys
    have E1 : (1 + C σ * X) * g₁ + g₂ = XW * (p₁ - X * X * s * u₁) := by
      simp only [g₁, g₂, lam, μ]
      linear_combination -h1 + lam * hb - μ * hkA - X ^ 2 * u₁ * hκ
    have E2 : (1 + C σ * X - (C α * X + C β) * r) * g₁ + g₂ =
        XW * (p₂ - (X ^ 2 + 3 * C α * X + 3 * C β) * s * u₂) := by
      simp only [g₁, g₂, lam, μ]
      linear_combination -h2 + lam * hb - μ * hkO -
        (X ^ 2 + 3 * C α * X + 3 * C β) * u₂ * hκ
    set A := δ * ((p₁ - X * X * s * u₁) - (p₂ - (X ^ 2 + 3 * C α * X + 3 * C β) * s * u₂)) -
      s' * g₁
    set B := δ * ((1 + C σ * X) * (p₂ - (X ^ 2 + 3 * C α * X + 3 * C β) * s * u₂) -
      (1 + C σ * X - (C α * X + C β) * r) * (p₁ - X * X * s * u₁)) - s' * g₂
    have hg₁ : g₁ = XW * A := by
      simp only [A]
      linear_combination -g₁ * hδ + δ * E1 - δ * E2
    have hg₂ : g₂ = XW * B := by
      simp only [B]
      linear_combination -g₂ * hδ - δ * (1 + C σ * X - (C α * X + C β) * r) * E1 +
        δ * (1 + C σ * X) * E2
    have hf : f = A • (XW, 0) + B • (0, XW) + lam • ((3 : ℤ_[3][X]), -b) + μ • (-bh, 3 * ys) := by
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_zero, zero_add,
          add_zero]
      · linear_combination hg₁
      · linear_combination hg₂
    rw [hf]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ ?_ <;>
      exact Submodule.subset_span (by simp [XW])
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨Ideal.mem_span_pair.mpr ⟨1 + C σ * X, 0, by ring⟩,
          Ideal.mem_span_pair.mpr ⟨1 + C σ * X - (C α * X + C β) * r, 0, by ring⟩⟩
      · exact ⟨Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩, Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩⟩
      · exact ⟨Ideal.mem_span_pair.mpr ⟨0, -r, by linear_combination hb⟩,
          Ideal.mem_span_pair.mpr ⟨0, -r, by linear_combination hb⟩⟩
      · exact ⟨Ideal.mem_span_pair.mpr ⟨0, kA, by linear_combination -hkA⟩,
          Ideal.mem_span_pair.mpr ⟨0, kO, by linear_combination -hkO⟩⟩
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨by simpa [mul_add, add_add_add_comm] using add_mem hx.1 hy.1,
        by simpa [mul_add, add_add_add_comm] using add_mem hx.2 hy.2⟩
    | smul c x _ hx =>
      exact ⟨by simpa [mul_add, mul_left_comm] using Ideal.mul_mem_left _ c hx.1,
        by simpa [mul_add, mul_left_comm] using Ideal.mul_mem_left _ c hx.2⟩

/-- **The triads' cokernel over `ℤ₃`** on `N = 3^a` notes, `a ≥ 1`:
`ℤ₃[z]² / (z w, col₁, col₂) ≅ ℤ₃ × Z/3^a × Z/3^(a+1) × Z/3^a`. -/
noncomputable def triadThreeAdicEquiv (hβ : β = 2 + 3 * γ) (a : ℕ) (ha : 1 ≤ a)
    (hb : b = 3 + 3 * C σ * X + X ^ 2 * r) (hr : IsUnit (r.coeff 0))
    (hA : X ^ 2 ∣ 3 * ys - bh * (1 + C σ * X))
    (hdet : b * bh - 9 * ys = X ^ 2 * (eisQ α β * R₁)) (hR₁ : IsUnit (R₁.coeff 0)) :
    ((ℤ_[3][X] × ℤ_[3][X]) ⧸ (triadSpan a b bh ys).toAddSubgroup) ≃+
      (ℤ_[3] × ZMod (3 ^ a)) × (ZMod (3 ^ (a + 1)) × ZMod (3 ^ a)) :=
  have hβu : IsUnit β := isUnit_of_toZMod_ne_zero (by rw [toZMod_beta hβ]; decide)
  (QuotientAddGroup.quotientAddEquivOfEq
      (triadPhi_ker (α := α) (β := β) a hb hr hβu hA hdet hR₁).symm).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective _ (triadPhi_surjective a hr hβu)).trans
      (AddEquiv.prodCongr (factorAEquiv a) (factorOEquiv hβ a ha)))

end TriadCore

end Sandpile
