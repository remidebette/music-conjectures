module

public import KnownResults.GroupTheory.SpecificGroups.SLTransvectionGroups
public import MusicConjectures.Chords.BCIIndexBound
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The least number of points for `SL(n, q)`

Let `n ≥ 3`, and let `F` be a field with `q` elements. If `SL(n, F)` acts on a finite set and some
transvection with centre `v` moves a point, then the set has at least `q ^ (n - 1)` points
(`card_pow_le_of_rankOne_ne`).

*Proof.* The transvections with centre `v` form a group `E` with `q ^ (n - 1)` elements. A
character of `E` is `1 + v w ↦ ψ (w x)` for a fixed character `ψ` of `F` and a column `x`
(`AddChar.exists_eq_comp_linearMap`), and it is trivial if and only if `x` is in the line of `v`.
The matrices that fix `v` permute the other columns transitively (`exists_mulVec_eq_and_eq`), so
the characters other than the trivial one as well, and `MulAction.card_le_of_forall_exists_conj`
applies.

The exact least number is `(q ^ n - 1) / (q - 1)` but for a few pairs `(n, q)`: B. N. Cooperstein,
*Minimal degree for a permutation representation of a classical group*, Israel J. Math. 30 (1978),
213–235. The bound here is enough for the use made of it.
-/

@[expose] public section

/-- Let `ψ` be a character of a finite field `F`, other than the trivial one. Each character of a
finite vector space over `F` is `ψ` composed with a linear form. -/
theorem AddChar.exists_eq_comp_linearMap {F K : Type*} [Field F] [Finite F] [AddCommGroup K]
    [Module F K] [Finite K] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : AddChar K ℂ) :
    ∃ f : K →ₗ[F] F, ∀ x, χ x = ψ (f x) := by
  classical
  have := Fintype.ofFinite K
  have : Module.Finite F K := Module.Finite.of_finite
  have : Finite (Module.Dual F K) := Module.finite_of_finite F
  let e : Module.Dual F K → AddChar K ℂ := fun f => ψ.compAddMonoidHom f.toAddMonoidHom
  have he : ∀ f x, e f x = ψ (f x) := fun _ _ => rfl
  have hinj : Function.Injective e := fun f g h => by
    by_contra hfg
    refine hψ (DFunLike.ext _ _ fun a => ?_)
    obtain ⟨x, hx⟩ : ∃ x, (f - g) x ≠ 0 := by
      by_contra! hc
      exact hfg (sub_eq_zero.1 (LinearMap.ext hc))
    have h1 := DFunLike.congr_fun h ((a * ((f - g) x)⁻¹) • x)
    rw [he, he] at h1
    have h2 : a = f ((a * ((f - g) x)⁻¹) • x) - g ((a * ((f - g) x)⁻¹) • x) := by
      rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    rw [h2, AddChar.map_sub_eq_div, h1, one_apply]
    exact div_self (ψ.val_isUnit _).ne_zero
  have hcard : Nat.card (AddChar K ℂ) ≤ Nat.card (Module.Dual F K) := by
    rw [Nat.card_eq_fintype_card, AddChar.card_eq, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F),
      Module.natCard_eq_pow_finrank (K := F) (V := Module.Dual F K),
      Subspace.dual_finrank_eq]
  obtain ⟨f, hf⟩ := (Function.Injective.bijective_of_nat_card_le hinj hcard).2 χ
  exact ⟨f, fun x => by rw [← hf, he]⟩

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "SLₙ" => Matrix.SpecialLinearGroup n F

omit [DecidableEq n] in
theorem exists_dotProduct_eq_one_of_notMem {W : Submodule F (n → F)} {x : n → F} (hx : x ∉ W) :
    ∃ w : n → F, (∀ y ∈ W, w ⬝ᵥ y = 0) ∧ w ⬝ᵥ x = 1 := by
  classical
  obtain ⟨w, h, h'⟩ := exists_dotProduct_eq_zero_of_notMem hx
  exact ⟨(w ⬝ᵥ x)⁻¹ • w, fun y hy => by rw [smul_dotProduct, h y hy, smul_zero], by
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h']⟩

theorem exists_mulVec_eq_of_notMem {v x y : n → F} (hx : x ∉ Submodule.span F {v})
    (hy : y ∉ Submodule.span F {v, x}) : ∃ g : SLₙ, g.val *ᵥ v = v ∧ g.val *ᵥ x = y := by
  obtain ⟨r, hr, hrx⟩ := exists_dotProduct_eq_one_of_notMem hx
  obtain ⟨s, hs, hsy⟩ := exists_dotProduct_eq_one_of_notMem hy
  have hv := hr v (Submodule.mem_span_singleton_self v)
  have hv' := hs v (Submodule.subset_span (by simp))
  have hx' := hs x (Submodule.subset_span (by simp))
  let w := r + (1 - r ⬝ᵥ y) • s
  have h1 : w ⬝ᵥ v = 0 := by simp [w, hv, hv']
  have h2 : w ⬝ᵥ x = 1 := by simp [w, hrx, hx']
  have h3 : w ⬝ᵥ y = 1 := by simp [w, hsy]
  refine ⟨rankOne (y - x) w (by rw [dotProduct_sub, h2, h3, sub_self]), ?_, ?_⟩
  · rw [rankOne_mulVec, h1, zero_smul, add_zero]
  · rw [rankOne_mulVec, h2, one_smul, add_sub_cancel]

/-- For `n ≥ 3`, the elements of `SL(n, F)` that fix the column `v` permute transitively the columns
that are not in the line of `v`. -/
theorem exists_mulVec_eq_and_eq (hn : 3 ≤ Fintype.card n) {v x y : n → F}
    (hx : x ∉ Submodule.span F {v}) (hy : y ∉ Submodule.span F {v}) :
    ∃ g : SLₙ, g.val *ᵥ v = v ∧ g.val *ᵥ x = y := by
  classical
  by_cases h : y ∈ Submodule.span F {v, x}
  · obtain ⟨z, hz⟩ : ∃ z, z ∉ Submodule.span F {v, x} := by
      by_contra! hc
      have h1 := finrank_span_finset_le_card (R := F) ({v, x} : Finset (n → F))
      have h2 : Submodule.span F (({v, x} : Finset (n → F)) : Set (n → F)) = ⊤ := by
        rw [Finset.coe_pair]; exact Submodule.eq_top_iff'.2 hc
      rw [Set.finrank, h2, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
      have := Finset.card_le_two (a := v) (b := x)
      omega
    have hz' : z ∉ Submodule.span F {v, y} := fun hc => hz (Submodule.span_le.2 (by
      rintro _ (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact h) hc)
    obtain ⟨g, hg, hg'⟩ := exists_mulVec_eq_of_notMem hx hz
    obtain ⟨k, hk, hk'⟩ := exists_mulVec_eq_of_notMem hy hz'
    have hkk : ∀ u, (k⁻¹).val *ᵥ (k.val *ᵥ u) = u := fun u => by
      rw [mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, one_mulVec]
    refine ⟨k⁻¹ * g, ?_, ?_⟩
    · rw [coe_mul, ← mulVec_mulVec, hg]; conv_lhs => rw [← hk, hkk]
    · rw [coe_mul, ← mulVec_mulVec, hg', ← hk', hkk]
  · exact exists_mulVec_eq_of_notMem hx h

/-- **The least number of points.** Let `SL(n, F)` act on a finite set `X`, for `n ≥ 3` and `F` a
field with `q` elements. If a transvection with centre `v` moves a point, then `X` has at least
`q ^ (n - 1)` elements. -/
theorem card_pow_le_of_rankOne_ne [Finite F] (hn : 3 ≤ Fintype.card n) {X : Type*} [Finite X]
    (τ : SLₙ →* Equiv.Perm X) {v w₀ : n → F} (hv : v ≠ 0) (h₀ : w₀ ⬝ᵥ v = 0)
    (h : τ (rankOne v w₀ h₀) ≠ 1) : Nat.card F ^ (Fintype.card n - 1) ≤ Nat.card X := by
  classical
  let K : Submodule F (n → F) := LinearMap.ker ((dotProductBilin F F).flip v)
  have hK : ∀ w, w ∈ K ↔ w ⬝ᵥ v = 0 := fun _ => Iff.rfl
  have hcardK : Nat.card F ^ (Fintype.card n - 1) = Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K)]
    congr 1
    have h2 := ((dotProductBilin F F).flip v).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card] at h2
    · change _ = Module.finrank F (LinearMap.ker ((dotProductBilin F F).flip v))
      omega
    · intro a
      obtain ⟨x, hx⟩ := exists_dotProduct_eq_one hv
      refine ⟨a • x, ?_⟩
      change (a • x) ⬝ᵥ v = a
      rw [smul_dotProduct, dotProduct_comm, hx, smul_eq_mul, mul_one]
  rw [hcardK]
  let E := Multiplicative K
  let u : E →* Equiv.Perm X := MonoidHom.mk' (fun w => τ (rankOne v w.toAdd.1 w.toAdd.2))
    fun a b =>
      (congrArg τ (rankOne_mul_rankOne_left v _ _ a.toAdd.2 b.toAdd.2)).symm.trans
        (map_mul τ _ _)
  let := MulAction.compHom X u
  have hu : ∀ (a : E) (y : X), a • y = τ (rankOne v a.toAdd.1 a.toAdd.2) y := fun _ _ => rfl
  obtain ⟨x, hx⟩ : ∃ x : X, (Multiplicative.ofAdd (⟨w₀, h₀⟩ : K) : E) • x ≠ x := by
    by_contra! hc
    exact h (Equiv.ext hc)
  let := Fintype.ofFinite F
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ ≠ 1 := by
    have := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F (a := 1) one_ne_zero
    rwa [AddChar.mulShift_one] at this
  -- a character of `E` is given by a column
  have hchar : ∀ χ : E →* ℂˣ, χ ≠ 1 → ∃ x : n → F, x ∉ Submodule.span F {v} ∧
      ∀ w : K, ((χ (.ofAdd w) : ℂˣ) : ℂ) = ψ (w.1 ⬝ᵥ x) := by
    intro χ hχ
    let χ' : AddChar K ℂ :=
      { toFun := fun w => ((χ (.ofAdd w) : ℂˣ) : ℂ)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun a b => by simp }
    obtain ⟨f, hf⟩ := AddChar.exists_eq_comp_linearMap hψ χ'
    obtain ⟨g, hg⟩ := f.exists_extend
    have hx : ∀ w : K, f w = w.1 ⬝ᵥ fun i => g (Pi.single i 1) := fun w => by
      rw [← hg, LinearMap.comp_apply, Submodule.subtype_apply]
      conv_lhs => rw [pi_eq_sum_univ' w.1, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    refine ⟨fun i => g (Pi.single i 1), fun hm => hχ (MonoidHom.ext fun w => Units.ext ?_), fun w => ?_⟩
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
      refine (hf w.toAdd).trans ?_
      rw [hx, ← ha, dotProduct_smul, (hK _).1 w.toAdd.2, smul_zero, AddChar.map_zero_eq_one]
      rfl
    · rw [← hx]; exact hf w
  have : NeZero ((Monoid.exponent E : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  refine MulAction.card_le_of_forall_exists_conj (E := E) ℂ hx fun χ χ' hχ hχ' => ?_
  obtain ⟨x, hx, hxχ⟩ := hchar χ hχ
  obtain ⟨y, hy, hyχ⟩ := hchar χ' hχ'
  obtain ⟨g, hg, hg'⟩ := exists_mulVec_eq_and_eq (F := F) hn hx hy
  have hinv : (g⁻¹).val *ᵥ v = v := by
    conv_lhs => rw [← hg, mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, one_mulVec]
  let α : K ≃+ K :=
    { toFun := fun w => ⟨w.1 ᵥ* (g⁻¹).val, by rw [hK, ← dotProduct_mulVec, hinv]; exact w.2⟩
      invFun := fun w => ⟨w.1 ᵥ* g.val, by rw [hK, ← dotProduct_mulVec, hg]; exact w.2⟩
      left_inv := fun w => Subtype.ext (by
        change (w.1 ᵥ* (g⁻¹).val) ᵥ* g.val = w.1
        rw [vecMul_vecMul, ← coe_mul, inv_mul_cancel, coe_one, vecMul_one])
      right_inv := fun w => Subtype.ext (by
        change (w.1 ᵥ* g.val) ᵥ* (g⁻¹).val = w.1
        rw [vecMul_vecMul, ← coe_mul, mul_inv_cancel, coe_one, vecMul_one])
      map_add' := fun a b => Subtype.ext (add_vecMul _ _ _) }
  have hα : ∀ w : K, (α w).1 ᵥ* g.val = w.1 := fun w => congrArg Subtype.val (α.left_inv w)
  refine ⟨τ g, AddEquiv.toMultiplicative α, fun a z => ?_, MonoidHom.ext fun w => Units.ext ?_⟩
  · have h1 := mul_rankOne g v a.toAdd.1 (α a.toAdd).1 a.toAdd.2 (hα _)
    have h2 : rankOne (g.val *ᵥ v) (α a.toAdd).1 (by rw [hg]; exact (α a.toAdd).2) =
        rankOne v (α a.toAdd).1 (α a.toAdd).2 := Subtype.ext (by rw [coe_rankOne, hg]; rfl)
    rw [h2] at h1
    have h3 := Equiv.congr_fun (congrArg τ h1) z
    rw [map_mul, map_mul] at h3
    exact h3
  · refine (hxχ w.toAdd).trans (Eq.trans ?_ (hyχ (α w.toAdd)).symm)
    rw [← hg', dotProduct_mulVec, hα]

end Matrix.SpecialLinearGroup
