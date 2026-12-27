module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import MusicConjectures.Chords.BCIUnitaryGroup

/-!
# The number of isotropic vectors of a unitary space

Let `h` be a skew-hermitian form that is not degenerate on a space `V` of dimension `N` over a
finite field `K`, and let `q` be the number of elements of `K` that the involution fixes, so that
`|K| = q ^ 2` (`LinearMap.IsUnitaryForm.card_fixed`). The number `c` of vectors `x` with
`h (x, x) = 0` is given by `q c = q ^ (2 N) + (-q) ^ N (q - 1)`
(`LinearMap.IsUnitaryForm.card_isotropic`). *Proof.* By induction: `V` is the orthogonal sum of a
hyperbolic plane and a space of dimension `N - 2`.

So the number of isotropic vectors other than 0 is `(q ^ N + 1) (q ^ (N - 1) - 1)` for `N` odd and
`(q ^ N - 1) (q ^ (N - 1) + 1)` for `N` even: D. E. Taylor, *The Geometry of the Classical Groups*,
Heldermann (1992), Chapter 10. If a subgroup `H` of the unitary group and the scalars keep a set of
`b` of these vectors, their number divides `b` times the index of `H`
(`LinearMap.IsUnitaryGroup.card_isotropic_dvd`). So a prime that divides this number and not
`|K| - 1` divides the order of the unitary group (`LinearMap.IsUnitaryGroup.dvd_card`).
-/

@[expose] public section

/-- **Counting the points of a set kept by a subgroup.** If `H` keeps the subset `B` of an orbit of
`G`, the number of points of the orbit divides `[G : H] |B|`. -/
theorem MulAction.card_orbit_dvd_index_mul_card {G α : Type*} [Group G] [MulAction G α]
    (H : Subgroup G) {a : α} {B : Set α} [Finite B] (hB : B ⊆ MulAction.orbit G a)
    (hH : ∀ g ∈ H, ∀ b ∈ B, g • b ∈ B) :
    Nat.card (MulAction.orbit G a) ∣ H.index * Nat.card B := by
  classical
  let : MulAction H B :=
    { smul := fun g b => ⟨g.1 • b.1, hH _ g.2 _ b.2⟩
      one_smul := fun b => Subtype.ext (one_smul G b.1)
      mul_smul := fun g k b => Subtype.ext (mul_smul g.1 k.1 b.1) }
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel H B))
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits H B), Nat.card_sigma, Finset.mul_sum]
  refine Finset.dvd_sum fun ω _ => ?_
  set b : B := ω.out
  have h1 : MulAction.stabilizer H b = (MulAction.stabilizer G b.1).subgroupOf H := by
    ext g
    exact Subtype.ext_iff
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← MulAction.index_stabilizer H b, h1,
    ← MulAction.orbit_eq_iff.2 (hB b.2), ← MulAction.index_stabilizer G b.1, mul_comm]
  change _ ∣ (MulAction.stabilizer G b.1).relIndex H * H.index
  rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right]
  exact Subgroup.index_dvd_of_le inf_le_left

namespace LinearMap

universe u

variable {K : Type*} [Field K] {σ : K →+* K}

namespace IsUnitaryForm

section

variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₛₗ[σ] V →ₗ[K] K} (hU : IsUnitaryForm h)
include hU

/-- The solutions `c` of `c - σ c = s`. -/
theorem card_trace_eq {s : K} (hs : σ s = -s) :
    Nat.card {c : K // c - σ c = s} = Nat.card {a : K // σ a = a} := by
  obtain ⟨c₀, h₀⟩ := hU.trace s hs
  exact Nat.card_congr
    { toFun := fun c => ⟨c - c₀, by rw [map_sub]; linear_combination h₀ - c.2⟩
      invFun := fun a => ⟨a + c₀, by rw [map_add, a.2]; linear_combination h₀⟩
      left_inv := fun c => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun a => Subtype.ext (add_sub_cancel_right _ _) }

/-- The field has `q ^ 2` elements, if `q` of them are fixed. -/
theorem card_fixed [Finite K] : Nat.card K = Nat.card {a : K // σ a = a} ^ 2 := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨a, ha⟩ := hU.exists_ne
  have hd : a - σ a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hd' : σ (a - σ a) = -(a - σ a) := by rw [map_sub, hU.invol]; ring
  -- the values of `c - σ c` are the multiples of one of them by fixed elements
  let e : {a : K // σ a = a} ≃ {s : K // σ s = -s} :=
    { toFun := fun f => ⟨f * (a - σ a), by rw [map_mul, f.2, hd']; ring⟩
      invFun := fun s => ⟨s / (a - σ a), by rw [map_div₀, s.2, hd', neg_div_neg_eq]⟩
      left_inv := fun f => Subtype.ext (mul_div_cancel_right₀ _ hd)
      right_inv := fun s => Subtype.ext (div_mul_cancel₀ _ hd) }
  let F : K → {s : K // σ s = -s} := fun c => ⟨c - σ c, by rw [map_sub, hU.invol]; ring⟩
  have h1 : K ≃ Σ s : {s : K // σ s = -s}, {c : K // c - σ c = s.1} :=
    (Equiv.sigmaFiberEquiv F).symm.trans
      (Equiv.sigmaCongrRight fun s => Equiv.subtypeEquivRight fun c => Subtype.ext_iff)
  rw [Nat.card_congr h1, Nat.card_sigma, Finset.sum_congr rfl fun s _ => hU.card_trace_eq s.2,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_congr e, smul_eq_mul,
    pow_two]

/-- The number of pairs `(a, b)` with `σ b a - σ a b = s`. -/
theorem card_pairs [Finite K] {s : K} (hs : σ s = -s) [Decidable (s = 0)] :
    Nat.card {x : K × K // σ x.2 * x.1 - σ x.1 * x.2 = s} =
      (Nat.card K - 1) * Nat.card {a : K // σ a = a} + if s = 0 then Nat.card K else 0 := by
  classical
  have := Fintype.ofFinite K
  have h1 : {x : K × K // σ x.2 * x.1 - σ x.1 * x.2 = s} ≃
      Σ b : K, {a : K // σ b * a - σ a * b = s} :=
    { toFun := fun x => ⟨x.1.2, x.1.1, x.2⟩
      invFun := fun x => ⟨(x.2.1, x.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : ∀ b : K, b ≠ 0 → Nat.card {a : K // σ b * a - σ a * b = s} =
      Nat.card {a : K // σ a = a} := fun b hb => by
    have hb' : σ b ≠ 0 := (map_ne_zero σ).2 hb
    rw [← hU.card_trace_eq hs]
    exact Nat.card_congr
      { toFun := fun a => ⟨σ b * a, by rw [map_mul, hU.invol]; linear_combination a.2⟩
        invFun := fun c => ⟨(σ b)⁻¹ * c, by
          rw [map_mul, map_inv₀, hU.invol, mul_inv_cancel_left₀ hb']
          have := c.2
          field_simp
          linear_combination this⟩
        left_inv := fun a => Subtype.ext (inv_mul_cancel_left₀ hb' _)
        right_inv := fun c => Subtype.ext (mul_inv_cancel_left₀ hb' _) }
  have h3 : Nat.card {a : K // σ 0 * a - σ a * 0 = s} = if s = 0 then Nat.card K else 0 := by
    split_ifs with h0
    · exact Nat.card_congr (Equiv.subtypeUnivEquiv fun a => by rw [h0, map_zero]; ring)
    · have : IsEmpty {a : K // σ 0 * a - σ a * 0 = s} := ⟨fun ⟨a, ha⟩ => h0 (by
        rw [← ha, map_zero]; ring)⟩
      exact Nat.card_of_isEmpty
  rw [Nat.card_congr h1, Nat.card_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h3,
    Finset.sum_congr rfl fun b hb => h2 b (Finset.ne_of_mem_erase hb), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul, add_comm]

/-- There is an isotropic vector in dimension 2 or more. -/
theorem exists_isotropic_ne_zero [FiniteDimensional K V] (hdim : 2 ≤ Module.finrank K V) :
    ∃ v, v ≠ 0 ∧ h v v = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨x, hx⟩ := _root_.exists_ne (0 : V)
  by_cases hxx : h x x = 0
  · exact ⟨x, hx, hxx⟩
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := h x) fun h0 => by
    rw [h0] at hxx; exact hxx rfl
  have : Nontrivial (LinearMap.ker (h x)) :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨⟨y, hxy⟩, hy⟩ := _root_.exists_ne (0 : LinearMap.ker (h x))
  rw [LinearMap.mem_ker] at hxy
  by_cases hyy : h y y = 0
  · exact ⟨y, fun h0 => hy (Subtype.ext h0), hyy⟩
  obtain ⟨c, hc⟩ := hU.norm (-(h x x / h y y)) (by
    rw [map_neg, map_div₀, hU.apply_self, hU.apply_self, neg_div_neg_eq])
  refine ⟨x + c • y, fun h0 => hxx ?_, ?_⟩
  · have h1 := congrArg (h x) h0
    rwa [map_add, map_smul, hxy, smul_zero, add_zero, map_zero] at h1
  · simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, hxy, hU.eq_zero_symm hxy]
    have h5 : c * σ c * h y y = -h x x := by rw [hc]; field_simp
    linear_combination h5

/-- The dimension of the space orthogonal to `v` and `u`. -/
theorem finrank_ker_inf_ker [FiniteDimensional K V] {v u : V} (hvv : h v v = 0) (huu : h u u = 0)
    (hvu : h v u = 1) :
    Module.finrank K (LinearMap.ker (h v) ⊓ LinearMap.ker (h u) : Submodule K V) + 2 =
      Module.finrank K V := by
  have huv : h u v = -1 := by rw [hU.skew v u, hvu, map_one]
  have h1 : LinearMap.range ((h v).prod (h u)) = ⊤ := LinearMap.range_eq_top.2 fun x =>
    ⟨x.1 • u - x.2 • v, Prod.ext (by simp [hvv, hvu]) (by simp [huu, huv])⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker ((h v).prod (h u))
  rw [h1, finrank_top, Module.finrank_prod, Module.finrank_self, LinearMap.ker_prod] at h2
  omega

/-- The form on the space orthogonal to `v` and `u`. -/
theorem isUnitaryForm_domRestrict {v u : V} (hvv : h v v = 0) (huu : h u u = 0)
    (hvu : h v u = 1) : IsUnitaryForm (h.domRestrict₁₂
      (LinearMap.ker (h v) ⊓ LinearMap.ker (h u)) (LinearMap.ker (h v) ⊓ LinearMap.ker (h u))) where
  invol := hU.invol
  exists_ne := hU.exists_ne
  trace := hU.trace
  norm := hU.norm
  skew := fun x y => hU.skew x y
  nondeg := fun x hx => by
    have huv : h u v = -1 := by rw [hU.skew v u, hvu, map_one]
    obtain ⟨y, hy⟩ := hU.nondeg x fun h0 => hx (Subtype.ext h0)
    refine ⟨⟨y - h v y • u + h u y • v, by simp [hvu, hvv], by simp [huu, huv]⟩, ?_⟩
    change h x (y - h v y • u + h u y • v) ≠ 0
    rw [map_add, map_sub, map_smul, map_smul, hU.eq_zero_symm x.2.1, hU.eq_zero_symm x.2.2]
    simpa using hy

end

/-- **The number of isotropic vectors.** -/
theorem card_isotropic [Finite K] (n : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : V →ₛₗ[σ] V →ₗ[K] K), IsUnitaryForm h → Module.finrank K V = n →
    (Nat.card {a : K // σ a = a} : ℤ) * Nat.card {x : V // h x x = 0} =
      (Nat.card {a : K // σ a = a} : ℤ) ^ (2 * n) +
        (-(Nat.card {a : K // σ a = a} : ℤ)) ^ n * (Nat.card {a : K // σ a = a} - 1) := by
  classical
  induction n using Nat.twoStepInduction with
  | zero =>
    intro V _ _ _ h hU hn
    have : Subsingleton V := Module.finrank_zero_iff.1 hn
    have : Unique {x : V // h x x = 0} :=
      { default := ⟨0, map_zero _⟩, uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
    rw [Nat.card_unique (α := {x : V // h x x = 0})]
    ring
  | one =>
    intro V _ _ _ h hU hn
    have : Unique {x : V // h x x = 0} :=
      { default := ⟨0, map_zero _⟩
        uniq := fun ⟨x, hx⟩ => Subtype.ext (by
          by_contra h0
          obtain ⟨y, hy⟩ := hU.nondeg x h0
          obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' x h0).1 hn y
          exact hy (by rw [map_smul, hx, smul_zero])) }
    rw [Nat.card_unique (α := {x : V // h x x = 0})]
    ring
  | more n ih _ =>
    intro V _ _ _ h hU hn
    have := Fintype.ofFinite K
    have : Finite V := Module.finite_of_finite K
    obtain ⟨v, hv, hvv⟩ := hU.exists_isotropic_ne_zero (by omega)
    obtain ⟨u, hvu, huu⟩ := hU.exists_eq_one hv hvv
    have huv : h u v = -1 := by rw [hU.skew v u, hvu, map_one]
    -- the space orthogonal to `u` and `v`
    let W : Submodule K V := LinearMap.ker (h v) ⊓ LinearMap.ker (h u)
    have hW : ∀ x, x ∈ W ↔ h v x = 0 ∧ h u x = 0 := fun x => Iff.rfl
    have hproj : ∀ x, x - h v x • u + h u x • v ∈ W := fun x => by
      rw [hW]
      constructor
      · simp [hvu, hvv]
      · simp [huu, huv]
    let h' : W →ₛₗ[σ] W →ₗ[K] K := h.domRestrict₁₂ W W
    have hh' : ∀ x y : W, h' x y = h x y := fun _ _ => rfl
    have hU' : IsUnitaryForm h' := hU.isUnitaryForm_domRestrict hvv huu hvu
    let e : V ≃ W × K × K :=
      { toFun := fun x => (⟨_, hproj x⟩, h v x, -h u x)
        invFun := fun x => x.1 + x.2.1 • u + x.2.2 • v
        left_inv := fun x => by simp only; module
        right_inv := by
          rintro ⟨⟨w, hw⟩, a, b⟩
          obtain ⟨h1, h2⟩ := (hW w).1 hw
          have h3 : h v (w + a • u + b • v) = a := by simp [h1, hvu, hvv]
          have h4 : h u (w + a • u + b • v) = -b := by simp [h2, huu, huv]
          refine Prod.ext (Subtype.ext ?_) (Prod.ext h3 ?_)
          · change w + a • u + b • v - h v (w + a • u + b • v) • u +
              h u (w + a • u + b • v) • v = w
            rw [h3, h4]; module
          · change -h u (w + a • u + b • v) = b
            rw [h4, neg_neg] }
    have hWn : Module.finrank K W = n := by
      have := hU.finrank_ker_inf_ker hvv huu hvu
      change Module.finrank K W + 2 = _ at this
      omega
    have h1 : {x : V // h x x = 0} ≃
        Σ w : W, {x : K × K // σ x.2 * x.1 - σ x.1 * x.2 = -h' w w} :=
      (e.subtypeEquiv (q := fun x : W × K × K =>
        σ x.2.2 * x.2.1 - σ x.2.1 * x.2.2 = -h' x.1 x.1) fun x => by
          obtain ⟨⟨⟨w, hw⟩, a, b⟩, rfl⟩ := e.symm.surjective x
          rw [Equiv.apply_symm_apply]
          obtain ⟨h1, h2⟩ := (hW w).1 hw
          change h (w + a • u + b • v) (w + a • u + b • v) = 0 ↔ σ b * a - σ a * b = -h w w
          simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
            RingHom.id_apply, h1, h2, hU.eq_zero_symm h1, hU.eq_zero_symm h2, huu, hvv, huv, hvu]
          constructor <;> intro h3 <;> linear_combination h3).trans
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have := Fintype.ofFinite W
    have h2 : ∀ w : W, Nat.card {x : K × K // σ x.2 * x.1 - σ x.1 * x.2 = -h' w w} =
        (Nat.card K - 1) * Nat.card {a : K // σ a = a} + if h' w w = 0 then Nat.card K else 0 :=
      fun w => by
        rw [hU.card_pairs (by rw [map_neg, hU'.apply_self])]
        simp only [neg_eq_zero]
    have h3 := ih W h' hU' hWn
    have h4 : 1 ≤ Nat.card K := Nat.card_pos
    rw [Nat.card_congr h1, Nat.card_sigma, Finset.sum_congr rfl fun w _ => h2 w,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := W), hWn]
    push_cast [h4]
    have h5 : (Nat.card K : ℤ) = (Nat.card {a : K // σ a = a} : ℤ) ^ 2 := by
      exact_mod_cast hU.card_fixed
    rw [h5]
    linear_combination (Nat.card {a : K // σ a = a} : ℤ) ^ 2 * h3

end IsUnitaryForm

variable {V : Type u} [AddCommGroup V] [Module K V] {h : V →ₛₗ[σ] V →ₗ[K] K}
  {Γ : Subgroup (V ≃ₗ[K] V)}

/-- **A set of isotropic vectors kept by a subgroup `H`** and by the scalars: the number of isotropic
vectors other than 0 divides its number of elements times the index of `H`. -/
theorem IsUnitaryGroup.card_isotropic_dvd [Finite K] [FiniteDimensional K V]
    (hΓ : IsUnitaryGroup h Γ) {v : V} (hv : v ≠ 0) (hvv : h v v = 0) (H : Subgroup Γ) {B : Set V}
    (hB : ∀ x ∈ B, x ≠ 0 ∧ h x x = 0) (hBK : ∀ x ∈ B, ∀ c : Kˣ, c • x ∈ B)
    (hBH : ∀ g ∈ H, ∀ x ∈ B, g.1 x ∈ B) :
    Nat.card {x : V // h x x = 0} - 1 ∣ H.index * Nat.card B := by
  classical
  have : Finite V := Module.finite_of_finite K
  have : Finite Γ := Finite.of_injective (fun g : Γ => (g.1 : V → V)) fun g k hgk =>
    Subtype.ext (LinearEquiv.ext (congrFun hgk))
  let : MulAction (Γ × Kˣ) V :=
    { smul := fun g x => g.2 • g.1.1 x
      one_smul := fun x => one_smul Kˣ x
      mul_smul := fun g k x => by
        change (g.2 * k.2) • g.1.1 (k.1.1 x) = g.2 • g.1.1 (k.2 • k.1.1 x)
        rw [Units.smul_def k.2, map_smul, mul_smul]
        rfl }
  have h1 : MulAction.orbit (Γ × Kˣ) v = {x : V | h x x = 0} \ {0} := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨?_, ?_⟩
      · change h (g.2.1 • g.1.1 v) (g.2.1 • g.1.1 v) = 0
        rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, hΓ.apply_apply, hvv, smul_zero, smul_zero]
      · exact (smul_ne_zero_iff_ne g.2).2 ((LinearEquiv.map_ne_zero_iff _).2 hv)
    · rintro ⟨h2, h3⟩
      obtain ⟨g, hg, c, hc, hgc⟩ := hΓ.transitive v x hv h3 hvv h2
      refine ⟨(⟨g, hg⟩, (Units.mk0 c hc)⁻¹), ?_⟩
      change (Units.mk0 c hc)⁻¹ • g v = x
      rw [hgc, inv_smul_eq_iff]
      rfl
  have h2 := MulAction.card_orbit_dvd_index_mul_card (H.prod (⊤ : Subgroup Kˣ)) (a := v) (B := B)
    (h1 ▸ fun x hx => ⟨(hB x hx).2, (hB x hx).1⟩) fun g hg x hx => hBK _ (hBH _ hg.1 x hx) g.2
  rwa [Subgroup.index_prod, Subgroup.index_top, mul_one, Nat.card_coe_set_eq, h1,
    Set.ncard_sdiff_singleton_of_mem (map_zero (h 0))] at h2

/-- A prime that divides the number of isotropic vectors other than 0, and not `|K| - 1`, divides
the order of the unitary group. -/
theorem IsUnitaryGroup.dvd_card [Finite K] [FiniteDimensional K V] (hΓ : IsUnitaryGroup h Γ) {v : V}
    (hv : v ≠ 0) (hvv : h v v = 0) {r : ℕ} (hr : r.Prime) (hrK : ¬ r ∣ Nat.card K - 1)
    (hrc : r ∣ Nat.card {x : V // h x x = 0} - 1) : r ∣ Nat.card Γ := by
  have h1 := hΓ.card_isotropic_dvd hv hvv ⊥ (B := Set.range fun c : Kˣ => c • v) (by
      rintro _ ⟨c, rfl⟩
      exact ⟨(smul_ne_zero_iff_ne c).2 hv, by simp [Units.smul_def, hvv]⟩) (by
      rintro _ ⟨c, rfl⟩ d
      exact ⟨d * c, mul_smul d c v⟩) (by
      rintro g rfl x hx
      exact hx)
  rw [Subgroup.index_bot, Nat.card_range_of_injective (f := fun c : Kˣ => c • v)
    fun c d hcd => Units.ext (smul_left_injective K hv hcd), Nat.card_units] at h1
  exact (hr.dvd_mul.1 (hrc.trans h1)).resolve_right hrK

end LinearMap
