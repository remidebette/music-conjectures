module

public import KnownResults.GroupTheory.SpecificGroups.PSLTransvectionGroups
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The automorphisms of `PSL(n, F)`, `n ≥ 3`, `F` a finite field

Every automorphism of `PSL(n, F)` is an automorphism of the field `F` on the entries, then possibly
the inverse transpose, then the conjugation by an element of `GL(n, F)`
(`Matrix.ProjectiveSpecialLinearGroup.exists_eq_conjGL_mul_mapAut_or`).
So the order of the group of automorphisms divides `2 |SL(n, F)| |Aut F|`
(`card_mulAut_dvd_two_mul`).

O. Schreier and B. L. van der Waerden, *Die Automorphismen der projektiven Gruppen*, Abh. Math. Sem.
Univ. Hamburg 6 (1928), 303–322, for all fields. The proof here is for finite fields. For `n = 2`
see `PSLTwoAutomorphisms.lean`.

*Proof.* Let `p` be the characteristic, and `φ` an automorphism. For a vector `v`, let `E` be the
group of the transvections with centre `v`, and `P` the stabiliser of the line of `v`.

* *The image of `E`* (`exists_map_centreImage`). The index of `P` is prime to `p`, so `φ(P)`
  contains a Sylow `p`-subgroup, and all the transvections with some axis. It is not the whole group, so it
  keeps a subspace `W`. The matrices that act trivially on `W` and on the quotient form a normal
  `p`-subgroup `R` of `φ(P)`, so the preimage of `R` is in `E`, the largest one of `P`. The elements
  of `E` other than 1 are conjugate, so those of `R` are too. One of them is a transvection, so all
  are, and `W` is a line or a hyperplane. By the orders, `φ(E) = R`.
* *The frame* (`KeepsCentres.exists_conjGL`). The images are of the same kind for all `v`, and after
  the inverse transpose they are groups of transvections with a given centre. A centre is on an axis
  when the two groups meet. So `φ` carries the vectors and the hyperplanes of the standard basis to
  those of another basis, and after a conjugation it keeps each group of matrices `1 + x e_{ij}`.
* *The field* (`exists_diagonal_ringEquiv`). Then `φ(1 + x e_{ij}) = 1 + α_{ij}(x) e_{ij}`, and the
  relation between the transvections gives `α_{ik}(x y) = α_{ij}(x) α_{jk}(y)`. After a conjugation
  by a diagonal matrix the `α_{ij}` are all equal, to an automorphism of `F`.
-/

@[expose] public section

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

local notation "SLₙ" => Matrix.SpecialLinearGroup n F
local notation "GLₙ" => Matrix.GeneralLinearGroup n F
local notation "PSLₙ" => Matrix.ProjectiveSpecialLinearGroup n F

/-! ### The two families of groups of transvections -/

theorem mem_centreImage {v : n → F} {x : PSLₙ} :
    x ∈ centreImage v ↔ ∃ w h, x = (rankOne v w h : SLₙ) := by
  constructor
  · rintro ⟨_, ⟨w, h, rfl⟩, rfl⟩; exact ⟨w, h, rfl⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨_, ⟨w, h, rfl⟩, rfl⟩

theorem mem_axisImage {w : n → F} {x : PSLₙ} :
    x ∈ axisImage w ↔ ∃ v h, x = (rankOne v w h : SLₙ) := by
  constructor
  · rintro ⟨_, ⟨w, h, rfl⟩, rfl⟩; exact ⟨w, h, rfl⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨_, ⟨w, h, rfl⟩, rfl⟩

theorem dualEquiv_rankOne (v w : n → F) (h : w ⬝ᵥ v = 0) :
    dualEquiv (rankOne v w h) =
      rankOne w (-v) (by rw [neg_dotProduct, dotProduct_comm, h, neg_zero]) := by
  have h1 : (rankOne v w h)⁻¹ = rankOne (-v) w (by rw [dotProduct_neg, h, neg_zero]) := by
    rw [inv_eq_iff_mul_eq_one, rankOne_mul_rankOne_right]
    exact Subtype.ext (by rw [coe_rankOne, add_neg_cancel, zero_vecMulVec, add_zero, coe_one])
  apply Subtype.ext
  rw [coe_dualEquiv, h1, coe_rankOne, coe_rankOne, transpose_add, transpose_one,
    transpose_vecMulVec]

theorem map_dualAut_centreImage (v : n → F) :
    (centreImage v).map (dualAut : MulAut PSLₙ).toMonoidHom = axisImage v := by
  ext x
  rw [mem_axisImage]
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨w, h, rfl⟩ := mem_centreImage.1 hy
    refine ⟨-w, by rw [dotProduct_neg, dotProduct_comm, h, neg_zero], ?_⟩
    change dualAut ((rankOne v w h : SLₙ) : PSLₙ) = _
    rw [dualAut_mk, dualEquiv_rankOne]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_rankOne, coe_rankOne, vecMulVec_neg, neg_vecMulVec]
  · rintro ⟨w, h, rfl⟩
    refine ⟨_, mem_centreImage.2
      ⟨-w, by rw [neg_dotProduct, dotProduct_comm, h, neg_zero], rfl⟩, ?_⟩
    change dualAut ((rankOne v (-w) _ : SLₙ) : PSLₙ) = _
    rw [dualAut_mk, dualEquiv_rankOne]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_rankOne, coe_rankOne, neg_vecMulVec, vecMulVec_neg, neg_neg]

theorem map_dualAut_axisImage (v : n → F) :
    (axisImage v).map (dualAut : MulAut PSLₙ).toMonoidHom = centreImage v := by
  rw [← map_dualAut_centreImage, Subgroup.map_map]
  convert Subgroup.map_id _
  exact MonoidHom.ext fun x => DFunLike.congr_fun dualAut_mul_self x

variable [Finite F]

theorem card_centreImage {v : n → F} (hv : v ≠ 0) :
    Nat.card (centreImage v) = Nat.card F ^ (Fintype.card n - 1) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : Nonempty n := (Function.ne_iff.1 hv).nonempty
  let f : (n → F) →ₗ[F] F := (dotProductBilin F F).flip v
  have hf : ∀ u, f u = u ⬝ᵥ v := fun _ => rfl
  have h1 : Module.finrank F (LinearMap.ker f) = Fintype.card n - 1 := by
    have h2 := f.finrank_range_add_finrank_ker
    have h3 : LinearMap.range f = ⊤ := by
      refine LinearMap.range_eq_top.2 fun a => ?_
      obtain ⟨x, hx⟩ := exists_dotProduct_eq_one hv
      exact ⟨a • x, by rw [hf, smul_dotProduct, dotProduct_comm, hx, smul_eq_mul, mul_one]⟩
    rw [h3, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h2
    omega
  rw [← h1, ← Module.natCard_eq_pow_finrank]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun w : LinearMap.ker f => (⟨(rankOne v w.1 w.2 : SLₙ), mem_centreImage.2 ⟨_, _, rfl⟩⟩ :
      centreImage v)) ⟨fun w w' h => ?_, ?_⟩)).symm
  · have h2 := congrArg Subtype.val (eq_of_mk_eq_mk (p := p) (rankOne_pow _) (rankOne_pow _)
      (congrArg Subtype.val h))
    replace h2 := add_left_cancel (show 1 + vecMulVec v w.1 = 1 + vecMulVec v w'.1 from h2)
    obtain ⟨x, hx⟩ := exists_dotProduct_eq_one hv
    rw [dotProduct_comm] at hx
    have h3 := congrArg (x ᵥ* ·) h2
    simp only [vecMul_vecMulVec, hx, one_smul] at h3
    exact Subtype.ext h3
  · rintro ⟨x, hx⟩
    obtain ⟨w, h, rfl⟩ := mem_centreImage.1 hx
    exact ⟨⟨w, h⟩, rfl⟩

theorem card_axisImage {v : n → F} (hv : v ≠ 0) :
    Nat.card (axisImage v) = Nat.card F ^ (Fintype.card n - 1) := by
  rw [← map_dualAut_centreImage, Subgroup.card_map_of_injective (MulEquiv.injective _),
    card_centreImage hv]

/-- **An automorphism of `PSL(n, F)`**, `n ≥ 3`, carries the group of the transvections with a given
centre to one of the same kind, or to the group of the transvections with a given axis. -/
theorem exists_map_centreImage (hn : 3 ≤ Fintype.card n) (φ : MulAut PSLₙ) {v : n → F}
    (hv : v ≠ 0) : ∃ u : n → F, u ≠ 0 ∧ ((centreImage v).map φ.toMonoidHom = centreImage u ∨
      (centreImage v).map φ.toMonoidHom = axisImage u) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have := Fintype.ofFinite F
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hpF : p ∣ Nat.card F := by
    obtain ⟨m, -, h⟩ := FiniteField.card F p
    rw [Nat.card_eq_fintype_card, h]
    exact dvd_pow_self p m.ne_zero
  let P := MulAction.stabilizer PSLₙ (Projectivization.mk F v hv)
  let M := P.map φ.toMonoidHom
  have hPmem : ∀ g : SLₙ, (g : PSLₙ) ∈ P ↔ ∃ l : F, g.val *ᵥ v = l • v := fun g => by
    rw [MulAction.mem_stabilizer_iff, smul_proj_mk, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff']
    exact exists_congr fun l => eq_comm
  have hMmem : ∀ x, φ x ∈ M ↔ x ∈ P := fun x =>
    ⟨fun ⟨y, hy, h⟩ => φ.injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  -- the index
  have hPi : P.index = Nat.card (Projectivization F (n → F)) :=
    MulAction.index_stabilizer_of_transitive _ _
  have hMi : M.index = P.index := Subgroup.index_map_equiv P φ
  have hNt : Nontrivial (Projectivization F (n → F)) := by
    obtain ⟨u, hu⟩ : ∃ u, LinearIndependent F ![v, u] := by
      obtain ⟨u, -, hu⟩ := exists_linearIndependent hn 0 v hv
      exact ⟨u, hu⟩
    refine ⟨⟨.mk F v hv, .mk F u (hu.ne_zero 1), fun h => ?_⟩⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 h
    have h0 : a ≠ 0 := by rintro rfl; exact hv (by rw [← ha, zero_smul])
    exact (LinearIndependent.pair_iff' hv).1 hu a⁻¹ (by
      rw [← ha, smul_smul, inv_mul_cancel₀ h0, one_smul])
  have hpP : ¬ p ∣ P.index := fun h => by
    rw [hPi] at h
    have h2 := Projectivization.card' F (n → F)
    have h3 : p ∣ Nat.card (n → F) := by
      rw [Module.natCard_eq_pow_finrank (K := F), Module.finrank_fintype_fun_eq_card]
      exact dvd_pow hpF (by omega)
    rw [h2] at h3
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1
      ((Nat.dvd_add_right (dvd_mul_of_dvd_left h _)).1 h3))
  have hMtop : M ≠ ⊤ := fun h => by
    have : M.index = 1 := by rw [h, Subgroup.index_top]
    rw [hMi, hPi] at this
    exact (Finite.one_lt_card (α := Projectivization F (n → F))).ne' this
  -- a Sylow subgroup in `M`
  obtain ⟨U, hU⟩ : ∃ U : Sylow p PSLₙ, (U : Subgroup PSLₙ) ≤ M := by
    obtain ⟨Q⟩ : Nonempty (Sylow p M) := inferInstance
    have h1 : IsPGroup p (Q.toSubgroup.map M.subtype) := Q.isPGroup.map _
    have h2 : ¬ p ∣ (Q.toSubgroup.map M.subtype).index := by
      rw [Subgroup.index_map_subtype]
      exact fun h => ((Fact.out : p.Prime).dvd_mul.1 h).elim Q.not_dvd_index (hMi ▸ hpP)
    exact ⟨h1.toSylow h2, Subgroup.map_subtype_le _⟩
  -- `M` contains all the transvections with some axis
  obtain ⟨w, hw, hwM⟩ : ∃ w : n → F, w ≠ 0 ∧ axisGroup w ≤ M.comap (QuotientGroup.mk' _) := by
    have h1 : IsPGroup p (axisImage v) := by
      rintro ⟨x, hx⟩
      obtain ⟨u, h, rfl⟩ := mem_axisImage.1 hx
      exact ⟨1, Subtype.ext (by
        change ((rankOne u v h : SLₙ) : PSLₙ) ^ p ^ 1 = 1
        rw [← QuotientGroup.mk_pow, pow_one, rankOne_pow]; rfl)⟩
    obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSLₙ Q U
    induction g using QuotientGroup.induction_on with
    | H g =>
      refine ⟨v ᵥ* (g⁻¹).val, fun h => hv ?_, ?_⟩
      · rw [← vecMul_one v, ← coe_one, ← inv_mul_cancel g, coe_mul, ← vecMul_vecMul, h, zero_vecMul]
      · rintro _ ⟨u, hu, rfl⟩
        have h2 := mul_rankOne g⁻¹ u _ v hu rfl
        have h3 : rankOne u (v ᵥ* (g⁻¹).val) hu =
            g * rankOne ((g⁻¹).val *ᵥ u) v (by rw [dotProduct_mulVec, hu]) * g⁻¹ := by
          rw [mul_assoc, ← h2, mul_inv_cancel_left]
        refine hU ?_
        rw [h3]
        exact ⟨_, hQ (mem_axisImage.2 ⟨_, _, rfl⟩), rfl⟩
  -- a subspace kept by `M`
  obtain ⟨W, hWM, hW0, hW1⟩ : ∃ W : Submodule F (n → F),
      (∀ A : SLₙ, (A : PSLₙ) ∈ M → ∀ x ∈ W, A.val *ᵥ x ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra! hc
    have h1 := eq_top_of_axisGroup_le hw hwM fun W hW => by
      by_cases h : W = ⊥
      · exact .inl h
      · exact .inr (hc W hW h)
    refine hMtop (eq_top_iff.2 fun x _ => ?_)
    induction x using QuotientGroup.induction_on with
    | H A => exact (h1 ▸ Subgroup.mem_top A : A ∈ M.comap (QuotientGroup.mk' _))
  let R : Subgroup PSLₙ := (unipotentGroup W).map (QuotientGroup.mk' _)
  have hRn : ∀ m ∈ M, ∀ x ∈ R, m * x * m⁻¹ ∈ R := by
    rintro m hm _ ⟨A, hA, rfl⟩
    induction m using QuotientGroup.induction_on with
    | H g => exact ⟨g * A * g⁻¹, conj_mem_unipotentGroup hA (hWM g hm)
        (hWM g⁻¹ (by rw [QuotientGroup.mk_inv]; exact M.inv_mem hm)), rfl⟩
  have hRU : R ≤ U := by
    have h1 : (U : Subgroup PSLₙ) ≤ Subgroup.normalizer (R : Set PSLₙ) := fun m hm => by
      rw [Subgroup.mem_normalizer_iff]
      refine fun x => ⟨hRn m (hU hm) x, fun h => ?_⟩
      have := hRn m⁻¹ (M.inv_mem (hU hm)) _ h
      simpa [mul_assoc] using this
    have h2 := U.isPGroup.to_sup_of_normal_right' (isPGroup_map_unipotentGroup W) h1
    exact le_sup_right.trans (U.maximal_isPGroup.2 h2 le_sup_left)
  -- its preimage
  have hN : R.comap φ.toMonoidHom ≤ centreImage v := by
    refine le_map_centreGroup (p := p) hn hv ?_ ?_ ?_
    · exact (isPGroup_map_unipotentGroup W).comap_of_injective _ φ.injective
    · exact fun B hB => (hPmem B).1 ((hMmem _).1 (hU (hRU hB)))
    · intro g hg x hx
      have h1 : (g : PSLₙ) ∈ P := (hPmem g).2 ⟨1, by rw [hg, one_smul]⟩
      have h2 := hRn _ ((hMmem _).2 h1) _ hx
      change φ _ ∈ R
      rw [map_mul, map_mul, map_inv]
      exact h2
  have hsymm : ∀ A ∈ unipotentGroup W, ∃ a h, φ.symm (A : PSLₙ) = (rankOne v a h : SLₙ) :=
    fun A hA => mem_centreImage.1 (hN (by
      change φ (φ.symm _) ∈ R
      rw [MulEquiv.apply_symm_apply]; exact ⟨A, hA, rfl⟩))
  -- one transvection
  obtain ⟨v₀, hv₀, hv₀0⟩ := W.ne_bot_iff.1 hW0
  obtain ⟨w₀, hw₀, hw₀0⟩ : ∃ w : n → F, (∀ y ∈ W, w ⬝ᵥ y = 0) ∧ w ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
      by_contra! hc; exact hW1 (Submodule.eq_top_iff'.2 hc)
    obtain ⟨w, hw, hw'⟩ := exists_dotProduct_eq_zero_of_notMem hx
    exact ⟨w, hw, by rintro rfl; exact hw' (zero_dotProduct _)⟩
  have ht₀ := rankOne_mem_unipotentGroup (hw₀ v₀ hv₀) hv₀ hw₀
  obtain ⟨a₀, ha₀, h₀⟩ := hsymm _ ht₀
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    have h1 : (rankOne v 0 ha₀ : SLₙ) = 1 := Subtype.ext (by simp)
    rw [h1, QuotientGroup.mk_one, MulEquiv.symm_apply_eq, map_one, ← QuotientGroup.mk_one] at h₀
    have h2 := congrArg Subtype.val (eq_of_mk_eq_mk (p := p) (rankOne_pow _) (one_pow _) h₀)
    rw [coe_rankOne, coe_one, add_eq_left, vecMulVec_eq_zero] at h2
    exact h2.elim hv₀0 hw₀0
  obtain ⟨u, hu, h⟩ := unipotentGroup_eq hW0 hW1 fun A hA => by
    have hAp := pow_eq_one_of_mem_unipotentGroup (p := p) hA
    obtain ⟨a, ha, h1⟩ := hsymm A hA
    rcases eq_or_ne a 0 with rfl | ha0
    · refine ⟨0, 0, zero_dotProduct _, ?_⟩
      have h2 : (rankOne v 0 ha : SLₙ) = 1 := Subtype.ext (by simp)
      rw [h2, QuotientGroup.mk_one, MulEquiv.symm_apply_eq, map_one, ← QuotientGroup.mk_one] at h1
      rw [eq_of_mk_eq_mk (p := p) hAp (one_pow _) h1]
      exact Subtype.ext (by simp)
    · obtain ⟨g, hg, hg'⟩ := exists_mul_eq hn ha ha₀ ha0 ha₀0
      have h2 : g * rankOne v a₀ ha₀ * g⁻¹ = rankOne v a ha := by
        rw [mul_rankOne g v a₀ a ha₀ hg', mul_inv_cancel_right]
        exact Subtype.ext (by rw [coe_rankOne, coe_rankOne, hg])
      obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (φ g)
      have h3 : (A : PSLₙ) = (k * rankOne v₀ w₀ (hw₀ v₀ hv₀) * k⁻¹ : SLₙ) := by
        rw [MulEquiv.symm_apply_eq] at h1 h₀
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hk, h1, h₀, ← h2,
          QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_mul,
          map_inv]
      have h4 : w₀ ᵥ* (k⁻¹).val ᵥ* k.val = w₀ := by
        rw [vecMul_vecMul, ← coe_mul, inv_mul_cancel, coe_one, vecMul_one]
      rw [mul_rankOne k v₀ w₀ _ _ h4, mul_inv_cancel_right] at h3
      exact ⟨_, _, _, eq_of_mk_eq_mk (p := p) hAp (rankOne_pow _) h3⟩
  refine ⟨u, hu, ?_⟩
  have hcard : Nat.card R = Nat.card F ^ (Fintype.card n - 1) := by
    rcases h with h | h
    · rw [← card_centreImage hu]; exact congrArg (fun K : Subgroup SLₙ =>
        Nat.card (K.map (QuotientGroup.mk' _))) h
    · rw [← card_axisImage hu]; exact congrArg (fun K : Subgroup SLₙ =>
        Nat.card (K.map (QuotientGroup.mk' _))) h
  have h0 : (R.comap φ.toMonoidHom).map φ.toMonoidHom = R :=
    Subgroup.map_comap_eq_self_of_surjective φ.surjective R
  have h1 : R.comap φ.toMonoidHom = centreImage v := by
    refine Subgroup.eq_of_le_of_card_ge hN ?_
    rw [card_centreImage hv, ← hcard, ← h0, Subgroup.card_map_of_injective φ.injective, h0]
  have h2 : (centreImage v).map φ.toMonoidHom = R := by rw [← h1, h0]
  rw [h2]
  rcases h with h | h
  · exact .inl (congrArg (fun K : Subgroup SLₙ => K.map (QuotientGroup.mk' _)) h)
  · exact .inr (congrArg (fun K : Subgroup SLₙ => K.map (QuotientGroup.mk' _)) h)

/-! ### The two families are not mixed -/

omit [Finite F] in
/-- The groups `centreImage v` and `axisImage w` meet when the centre is on the axis, and only
then. -/
theorem centreImage_inf_axisImage {v w : n → F} (hv : v ≠ 0) (hw : w ≠ 0) (hF : ringChar F ≠ 0) :
    centreImage v ⊓ axisImage w = ⊥ ↔ w ⬝ᵥ v ≠ 0 := by
  have : Fact (ringChar F).Prime :=
    ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hF⟩
  have : Nonempty n := (Function.ne_iff.1 hv).nonempty
  constructor
  · intro h h0
    have h1 : ((rankOne v w h0 : SLₙ) : PSLₙ) ∈ centreImage v ⊓ axisImage w :=
      ⟨mem_centreImage.2 ⟨_, _, rfl⟩, mem_axisImage.2 ⟨_, _, rfl⟩⟩
    rw [h, Subgroup.mem_bot, ← QuotientGroup.mk_one] at h1
    have h2 := congrArg Subtype.val
      (eq_of_mk_eq_mk (p := ringChar F) (rankOne_pow _) (one_pow _) h1)
    rw [coe_rankOne, coe_one, add_eq_left, vecMulVec_eq_zero] at h2
    exact h2.elim hv hw
  · refine fun h => (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := mem_centreImage.1 hx.1
    obtain ⟨b, hb, h1⟩ := mem_axisImage.1 hx.2
    have h2 := congrArg (fun A : SLₙ => A.val) (eq_of_mk_eq_mk (p := ringChar F) (rankOne_pow _)
      (rankOne_pow _) h1)
    replace h2 := add_left_cancel (show 1 + vecMulVec v a = 1 + vecMulVec b w from h2)
    -- the row `w` of the product kills `b`, and not `v`
    have h3 := congrArg (w ᵥ* ·) h2
    simp only [vecMul_vecMulVec, hb, zero_smul] at h3
    have h4 := (smul_eq_zero.1 h3).resolve_left h
    subst h4
    rw [show (rankOne v 0 ha : SLₙ) = 1 from Subtype.ext (by simp), QuotientGroup.mk_one]

theorem ringChar_ne_zero_of_finite : ringChar F ≠ 0 := by
  obtain ⟨p, hp⟩ := CharP.exists F
  rw [ringChar.eq F p]
  exact CharP.char_ne_zero_of_finite F p

theorem centreImage_ne_axisImage (hn : 3 ≤ Fintype.card n) {v w : n → F} (hv : v ≠ 0)
    (hw : w ≠ 0) : centreImage v ≠ axisImage w := fun h => by
  have : Fact (ringChar F).Prime :=
    ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right ringChar_ne_zero_of_finite⟩
  have : Nonempty n := (Function.ne_iff.1 hv).nonempty
  obtain ⟨u, hu, hu'⟩ := exists_linearIndependent hn v w hw
  have h1 : ((rankOne v u hu : SLₙ) : PSLₙ) ∈ axisImage w := h ▸ mem_centreImage.2 ⟨_, _, rfl⟩
  obtain ⟨b, hb, h2⟩ := mem_axisImage.1 h1
  have h3 := congrArg (fun A : SLₙ => A.val) (eq_of_mk_eq_mk (p := ringChar F) (rankOne_pow _)
    (rankOne_pow _) h2)
  replace h3 := add_left_cancel (show 1 + vecMulVec v u = 1 + vecMulVec b w from h3)
  obtain ⟨x, hx, hx'⟩ := exists_dotProduct_eq hu' 0 1
  have h4 := congrArg (· *ᵥ x) h3
  simp only [vecMulVec_mulVec, hx, hx', op_smul_eq_smul, one_smul, zero_smul] at h4
  exact hv h4

omit [Finite F] in
theorem conjGL_mk (g : GLₙ) (A B : SLₙ) (h : g.val * A.val = B.val * g.val) :
    conjGL g (A : PSLₙ) = B := by
  apply toPGL_injective
  rw [toPGL_conjGL, toPGL_mk, toPGL_mk, ← map_mul, ← map_inv, ← map_mul]
  refine congrArg _ ?_
  rw [mul_inv_eq_iff_eq_mul]
  exact Units.ext h

omit [Finite F] in
theorem conjGL_rankOne (g : GLₙ) (v w w' : n → F) (h : w ⬝ᵥ v = 0) (hw : w' ᵥ* g.val = w) :
    conjGL g ((rankOne v w h : SLₙ) : PSLₙ) =
      (rankOne (g.val *ᵥ v) w' (by rw [dotProduct_mulVec, hw, h]) : SLₙ) := by
  refine conjGL_mk g _ _ ?_
  rw [coe_rankOne, coe_rankOne, mul_add, add_mul, mul_one, one_mul, mul_vecMulVec,
    vecMulVec_mul, hw]

/-! ### The field automorphism -/

omit [DecidableEq n] in
/-- Maps `α i j`, for `i ≠ j`, that are additive and injective and satisfy the relation
`α i k (x y) = α i j x * α j k y`, are `x ↦ d i * σ x / d j`, for an automorphism `σ` of `F`. -/
theorem exists_diagonal_ringEquiv (hn : 3 ≤ Fintype.card n) {α : n → n → F → F}
    (hadd : ∀ {i j}, i ≠ j → ∀ x y, α i j (x + y) = α i j x + α i j y)
    (hinj : ∀ {i j}, i ≠ j → Function.Injective (α i j))
    (hmul : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → ∀ x y, α i k (x * y) = α i j x * α j k y) :
    ∃ (d : n → F) (σ : F ≃+* F), (∀ i, d i ≠ 0) ∧
      ∀ {i j}, i ≠ j → ∀ x, α i j x = d i * σ x * (d j)⁻¹ := by
  classical
  have h0 : ∀ {i j}, i ≠ j → α i j 0 = 0 := fun h => by simpa using hadd h 0 0
  have h1 : ∀ {i j}, i ≠ j → α i j 1 ≠ 0 := fun h h' =>
    one_ne_zero (hinj h (h'.trans (h0 h).symm))
  -- a third index
  have hthird : ∀ i j : n, ∃ k, k ≠ i ∧ k ≠ j := fun i j => by
    obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := Finset.univ)
      ((Finset.card_le_two).trans_lt (by rw [Finset.card_univ]; omega))
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hk
    exact ⟨k, hk⟩
  let β : n → n → F → F := fun i j x => α i j x / α i j 1
  have hα : ∀ {i j}, i ≠ j → ∀ x, α i j x = α i j 1 * β i j x := fun h x =>
    (mul_div_cancel₀ _ (h1 h)).symm
  have hβmul : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → ∀ x y, β i k (x * y) = β i j x * β j k y :=
    fun {i j k} h h' h'' x y => by
      have h2 := hmul h h' h'' 1 1
      rw [mul_one] at h2
      change α i k (x * y) / α i k 1 = α i j x / α i j 1 * (α j k y / α j k 1)
      rw [hmul h h' h'', h2, div_mul_div_comm]
  have hβ1 : ∀ {i j}, i ≠ j → β i j 1 = 1 := fun h => div_self (h1 h)
  have hrow : ∀ {i j k}, i ≠ j → i ≠ k → β i j = β i k := fun {i j k} h h' => by
    rcases eq_or_ne j k with rfl | h2
    · rfl
    · funext x
      have := hβmul h h2 h' x 1
      rwa [mul_one, hβ1 h2, mul_one, eq_comm] at this
  have hcol : ∀ {i j k}, i ≠ k → j ≠ k → β i k = β j k := fun {i j k} h h' => by
    rcases eq_or_ne i j with rfl | h2
    · rfl
    · funext x
      have := hβmul h2 h' h 1 x
      rwa [one_mul, hβ1 h2, one_mul] at this
  have hall : ∀ {i j k l}, i ≠ j → k ≠ l → β i j = β k l := fun {i j k l} h h' => by
    rcases eq_or_ne i l with rfl | h2
    · obtain ⟨m, hm, hm'⟩ := hthird i k
      rw [hrow h hm.symm, hcol hm.symm hm'.symm, hrow hm'.symm h']
    · rw [hrow h h2, hcol h2 h']
  obtain ⟨i₀⟩ : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j₀, hj₀, -⟩ := hthird i₀ i₀
  let σ₀ : F →+* F :=
    { toFun := β i₀ j₀
      map_one' := hβ1 hj₀.symm
      map_zero' := by change α i₀ j₀ 0 / _ = 0; rw [h0 hj₀.symm, zero_div]
      map_add' := fun x y => by
        change α i₀ j₀ (x + y) / _ = α i₀ j₀ x / _ + α i₀ j₀ y / _
        rw [hadd hj₀.symm, add_div]
      map_mul' := fun x y => by
        obtain ⟨m, hm, hm'⟩ := hthird i₀ j₀
        rw [hβmul hm.symm hm' hj₀.symm, hall hm.symm hj₀.symm, hall hm' hj₀.symm] }
  let σ : F ≃+* F := .ofBijective σ₀ (Finite.injective_iff_bijective.1 σ₀.injective)
  have hσ : ∀ {i j}, i ≠ j → ∀ x, β i j x = σ x := fun h x => congrFun (hall h hj₀.symm) x
  have ha : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → α i k 1 = α i j 1 * α j k 1 := fun h h' h'' => by
    have := hmul h h' h'' 1 1
    rwa [mul_one] at this
  have hinv : ∀ {j}, i₀ ≠ j → α i₀ j 1 * α j i₀ 1 = 1 := fun {j} h => by
    obtain ⟨m, hm, hm'⟩ := hthird i₀ j
    have h2 := ha h hm'.symm hm.symm
    have h3 := ha h.symm hm.symm hm'.symm
    refine mul_right_cancel₀ (h1 hm.symm) ?_
    rw [one_mul, mul_assoc, ← h3, ← h2]
  let d : n → F := fun i => if i = i₀ then 1 else α i i₀ 1
  have hd : ∀ {i}, i ≠ i₀ → d i = α i i₀ 1 := fun h => ite_eq_right h
  have hd₀ : d i₀ = 1 := ite_eq_left rfl
  refine ⟨d, σ, fun i => ?_, fun {i j} h x => ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [hd₀]; exact one_ne_zero
    · rw [hd hi]; exact h1 hi
  · rw [hα h, hσ h, mul_right_comm]
    congr 1
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hd₀, hd h.symm, one_mul]
      exact eq_inv_of_mul_eq_one_left (hinv h)
    · rcases eq_or_ne j i₀ with rfl | hj
      · rw [hd₀, hd hi, inv_one, mul_one]
      · rw [hd hi, hd hj, ha hi hj.symm h, eq_inv_of_mul_eq_one_left (hinv hj.symm)]

/-! ### The theorem -/

omit [Finite F] in
theorem map_conj_centreImage (g : SLₙ) (v : n → F) :
    (centreImage v).map (MulAut.conj (g : PSLₙ)).toMonoidHom = centreImage (g.val *ᵥ v) := by
  have h1 : ∀ (g : SLₙ) (v w : n → F) (h : w ⬝ᵥ v = 0), ∃ h',
      (g : PSLₙ) * (rankOne v w h : SLₙ) * (g : PSLₙ)⁻¹ =
        (rankOne (g.val *ᵥ v) (w ᵥ* (g⁻¹).val) h' : SLₙ) := fun g v w h => by
    have h2 : w ᵥ* (g⁻¹).val ᵥ* g.val = w := by
      rw [vecMul_vecMul, ← coe_mul, inv_mul_cancel, coe_one, vecMul_one]
    refine ⟨by rw [dotProduct_mulVec, h2, h], ?_⟩
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      mul_rankOne g v w _ h h2, mul_inv_cancel_right]
  ext x
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨w, h, rfl⟩ := mem_centreImage.1 hy
    obtain ⟨h', h2⟩ := h1 g v w h
    exact mem_centreImage.2 ⟨_, h', h2⟩
  · intro hx
    obtain ⟨w, h, rfl⟩ := mem_centreImage.1 hx
    have h2 : w ᵥ* g.val ᵥ* (g⁻¹).val = w := by
      rw [vecMul_vecMul, ← coe_mul, mul_inv_cancel, coe_one, vecMul_one]
    obtain ⟨h', h3⟩ := h1 g v (w ᵥ* g.val) (by rw [← dotProduct_mulVec, h])
    refine ⟨_, mem_centreImage.2 ⟨w ᵥ* g.val, by rw [← dotProduct_mulVec, h], rfl⟩, h3.trans ?_⟩
    exact congrArg _ (Subtype.ext (by rw [coe_rankOne, coe_rankOne, h2]))

omit [Finite F] in
theorem centreImage_smul {a : F} (ha : a ≠ 0) (v : n → F) :
    centreImage (a • v) = centreImage v := by
  have h1 : ∀ (a : F) (v : n → F), centreImage (a • v) ≤ centreImage v := fun a v x hx => by
    obtain ⟨w, h, rfl⟩ := mem_centreImage.1 hx
    rcases eq_or_ne a 0 with rfl | ha
    · refine mem_centreImage.2 ⟨0, zero_dotProduct _, congrArg _ (Subtype.ext ?_)⟩
      rw [coe_rankOne, coe_rankOne, zero_smul, zero_vecMulVec, vecMulVec_zero]
    · refine mem_centreImage.2 ⟨a • w, ?_, congrArg _ (Subtype.ext ?_)⟩
      · rwa [smul_dotProduct, ← dotProduct_smul]
      · rw [coe_rankOne, coe_rankOne, smul_vecMulVec, vecMulVec_smul]
  refine le_antisymm (h1 a v) ?_
  conv_lhs => rw [← one_smul F v, ← inv_mul_cancel₀ ha, mul_smul]
  exact h1 a⁻¹ (a • v)

omit [Finite F] in
theorem axisImage_smul {a : F} (ha : a ≠ 0) (v : n → F) : axisImage (a • v) = axisImage v := by
  rw [← map_dualAut_centreImage, centreImage_smul ha, map_dualAut_centreImage]

omit [Finite F] in
theorem map_map_mulAut (φ ψ : MulAut PSLₙ) (K : Subgroup PSLₙ) :
    (K.map ψ.toMonoidHom).map φ.toMonoidHom = K.map (φ * ψ).toMonoidHom :=
  Subgroup.map_map K _ _

omit [Finite F] in
theorem map_one_mulAut (K : Subgroup PSLₙ) : K.map (1 : MulAut PSLₙ).toMonoidHom = K :=
  Subgroup.map_id K

/-- An automorphism that keeps the family of the groups `centreImage`. -/
def KeepsCentres (φ : MulAut PSLₙ) : Prop :=
  ∀ v : n → F, v ≠ 0 → ∃ u : n → F, u ≠ 0 ∧ (centreImage v).map φ.toMonoidHom = centreImage u

/-- If one group `centreImage v` goes to a group of the same family, all do. -/
theorem keepsCentres_of_eq (hn : 3 ≤ Fintype.card n) {φ : MulAut PSLₙ} {v u : n → F} (hv : v ≠ 0)
    (hu : u ≠ 0) (h : (centreImage v).map φ.toMonoidHom = centreImage u) : KeepsCentres φ := by
  intro v' hv'
  refine (exists_map_centreImage hn φ hv').imp fun u' ⟨hu', h'⟩ =>
    ⟨hu', h'.resolve_right fun h' => ?_⟩
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SLₙ (Projectivization.mk F v hv)
    (Projectivization.mk F v' hv')
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at hg
  obtain ⟨a, ha⟩ := hg
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (φ g)
  have hgv : g.val *ᵥ v = a • v' := ha.symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hgv
    refine hv ?_
    rw [← one_mulVec v, ← coe_one, ← inv_mul_cancel g, coe_mul, ← mulVec_mulVec, hgv, mulVec_zero]
  have hku : k.val *ᵥ u ≠ 0 := fun h0 => hu (by
    rw [← one_mulVec u, ← coe_one, ← inv_mul_cancel k, coe_mul, ← mulVec_mulVec, h0, mulVec_zero])
  refine centreImage_ne_axisImage hn hku hu' ?_
  rw [← map_conj_centreImage, ← h, ← h', ← centreImage_smul ha0 v', ← hgv, ← map_conj_centreImage,
    map_map_mulAut, map_map_mulAut]
  refine congrArg (fun f : MulAut PSLₙ => (centreImage v).map f.toMonoidHom)
    (MulEquiv.ext fun x => ?_)
  change (k : PSLₙ) * φ x * (k : PSLₙ)⁻¹ = φ (g * x * (g : PSLₙ)⁻¹)
  rw [map_mul, map_mul, map_inv]
  exact hk ▸ rfl

theorem keepsCentres_or (hn : 3 ≤ Fintype.card n) (φ : MulAut PSLₙ) :
    KeepsCentres φ ∨ KeepsCentres (dualAut * φ) := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v, hv⟩ : ∃ v : n → F, v ≠ 0 := exists_ne 0
  obtain ⟨u, hu, h | h⟩ := exists_map_centreImage hn φ hv
  · exact .inl (keepsCentres_of_eq hn hv hu h)
  · refine .inr (keepsCentres_of_eq hn hv hu ?_)
    rw [← map_dualAut_axisImage u, ← h, map_map_mulAut]

theorem KeepsCentres.symm (hn : 3 ≤ Fintype.card n) {φ : MulAut PSLₙ} (h : KeepsCentres φ) :
    KeepsCentres φ⁻¹ := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v, hv⟩ : ∃ v : n → F, v ≠ 0 := exists_ne 0
  obtain ⟨u, hu, h1⟩ := h v hv
  refine keepsCentres_of_eq hn hu hv ?_
  rw [← h1, map_map_mulAut, inv_mul_cancel, map_one_mulAut]

/-- An automorphism that keeps the family of the groups `centreImage` keeps the family of the
groups `axisImage`. -/
theorem KeepsCentres.exists_map_axisImage (hn : 3 ≤ Fintype.card n) {φ : MulAut PSLₙ}
    (h : KeepsCentres φ) {w : n → F} (hw : w ≠ 0) :
    ∃ u : n → F, u ≠ 0 ∧ (axisImage w).map φ.toMonoidHom = axisImage u := by
  obtain ⟨u, hu, h1⟩ := exists_map_centreImage hn (φ * dualAut) hw
  have h2 : (centreImage w).map (φ * dualAut : MulAut PSLₙ).toMonoidHom =
      (axisImage w).map φ.toMonoidHom := by
    rw [← map_dualAut_centreImage, map_map_mulAut]
  rw [h2] at h1
  refine ⟨u, hu, h1.resolve_left fun h1 => ?_⟩
  obtain ⟨u', hu', h3⟩ := h.symm hn u hu
  refine centreImage_ne_axisImage hn hu' hw ?_
  rw [← h3, ← h1, map_map_mulAut, inv_mul_cancel, map_one_mulAut]

omit [Finite F] in
/-- The matrices of the form `1 + c e_i e_j`. -/
theorem exists_eq_transvection {i j : n} (hij : i ≠ j) {x : PSLₙ} (hF : ringChar F ≠ 0)
    (hx : x ∈ centreImage (Pi.single i (1 : F)))
    (hx' : x ∈ axisImage (Pi.single j (1 : F))) :
    ∃ c : F, x = (Matrix.SpecialLinearGroup.transvection hij c : SLₙ) := by
  have : Fact (ringChar F).Prime :=
    ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hF⟩
  have : Nonempty n := ⟨i⟩
  obtain ⟨a, ha, rfl⟩ := mem_centreImage.1 hx
  obtain ⟨b, hb, h1⟩ := mem_axisImage.1 hx'
  have h2 := congrArg (fun A : SLₙ => A.val) (eq_of_mk_eq_mk (p := ringChar F) (rankOne_pow _)
    (rankOne_pow _) h1)
  replace h2 := add_left_cancel
    (show 1 + vecMulVec (Pi.single i (1 : F)) a = 1 + vecMulVec b (Pi.single j (1 : F)) from h2)
  have h3 : a = b i • Pi.single j (1 : F) := by
    have := congrArg (Pi.single i (1 : F) ᵥ* ·) h2
    simpa only [vecMul_vecMulVec, single_one_dotProduct, Pi.single_eq_same, one_smul] using this
  refine ⟨b i, congrArg _ ?_⟩
  rw [transvection_eq_rankOne]
  apply Subtype.ext
  rw [coe_rankOne, coe_rankOne, h3, vecMulVec_smul, ← smul_vecMulVec, ← Pi.single_smul, smul_eq_mul,
    mul_one]

omit [Finite F] in
theorem map_conjGL_centreImage (g : GLₙ) (v : n → F) :
    (centreImage v).map (conjGL g : MulAut PSLₙ).toMonoidHom = centreImage (g.val *ᵥ v) := by
  have hg : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hg' : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext x
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨w, h, rfl⟩ := mem_centreImage.1 hy
    exact mem_centreImage.2 ⟨_, _, conjGL_rankOne g v w (w ᵥ* (g⁻¹).val) h (by
      rw [vecMul_vecMul, hg, vecMul_one])⟩
  · intro hx
    obtain ⟨w, h, rfl⟩ := mem_centreImage.1 hx
    exact ⟨_, mem_centreImage.2 ⟨w ᵥ* g.val, by rw [← dotProduct_mulVec, h], rfl⟩,
      conjGL_rankOne g v _ w _ rfl⟩

omit [Finite F] in
theorem map_conjGL_axisImage (g : GLₙ) (w w' : n → F) (hw : w' ᵥ* g.val = w) :
    (axisImage w).map (conjGL g : MulAut PSLₙ).toMonoidHom = axisImage w' := by
  have hg' : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext x
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨v, h, rfl⟩ := mem_axisImage.1 hy
    exact mem_axisImage.2 ⟨_, _, conjGL_rankOne g v w w' h hw⟩
  · intro hx
    obtain ⟨v, h, rfl⟩ := mem_axisImage.1 hx
    have h1 : g.val *ᵥ ((g⁻¹).val *ᵥ v) = v := by rw [mulVec_mulVec, hg', one_mulVec]
    refine ⟨_, mem_axisImage.2 ⟨(g⁻¹).val *ᵥ v, by rw [← hw, ← dotProduct_mulVec, h1, h], rfl⟩,
      (conjGL_rankOne g _ w w' _ hw).trans ?_⟩
    exact congrArg _ (Subtype.ext (by rw [coe_rankOne, coe_rankOne, h1]))

/-- After a conjugation, an automorphism that keeps the family of the groups `centreImage` keeps
each group of transvections of the standard frame. -/
theorem KeepsCentres.exists_conjGL (hn : 3 ≤ Fintype.card n) {φ : MulAut PSLₙ}
    (h : KeepsCentres φ) : ∃ g : GLₙ, ∀ {i j : n} (hij : i ≠ j) (c : F), ∃ c' : F,
      (conjGL g * φ) ((Matrix.SpecialLinearGroup.transvection hij c : SLₙ) : PSLₙ) =
        (Matrix.SpecialLinearGroup.transvection hij c' : SLₙ) := by
  have he : ∀ i : n, (Pi.single i 1 : n → F) ≠ 0 := fun i h => by
    simpa using congrFun h i
  choose v hv hv' using fun i => h _ (he i)
  choose w hw hw' using fun i => h.exists_map_axisImage hn (he i)
  have hinc : ∀ i j, w j ⬝ᵥ v i = 0 ↔ i ≠ j := fun i j => by
    rw [← not_iff_not, not_not, ← ne_eq,
      ← centreImage_inf_axisImage (hv i) (hw j) ringChar_ne_zero_of_finite, ← hv', ← hw',
      ← Subgroup.map_inf _ _ _ φ.injective, Subgroup.map_eq_bot_iff_of_injective _ φ.injective,
      centreImage_inf_axisImage (he i) (he j) ringChar_ne_zero_of_finite]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  let B : Matrix n n F := Matrix.of fun k i => v i k
  let C : Matrix n n F := Matrix.of w
  have hCB : C * B = diagonal fun i => w i ⬝ᵥ v i := by
    ext j i
    change w j ⬝ᵥ v i = _
    rcases eq_or_ne j i with rfl | hij
    · rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij, (hinc i j).2 hij.symm]
  have hdet : B.det ≠ 0 := fun h0 => by
    have h1 := congrArg det hCB
    rw [det_mul, h0, mul_zero, det_diagonal, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, -, hi⟩ := h1
    exact (hinc i i).1 hi rfl
  let g : GLₙ := GeneralLinearGroup.mkOfDetNeZero B hdet
  have hgB : g.val = B := rfl
  have hgi : (g⁻¹).val * B = 1 := by rw [← hgB, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hBe : ∀ i, B *ᵥ Pi.single i 1 = v i := fun i => by
    rw [mulVec_single_one]; rfl
  have hC : ∀ i, (centreImage (Pi.single i (1 : F))).map
      (conjGL g⁻¹ * φ : MulAut PSLₙ).toMonoidHom = centreImage (Pi.single i 1) := fun i => by
    have h1 : (g⁻¹).val *ᵥ v i = Pi.single i 1 := by
      rw [← hBe, mulVec_mulVec, hgi, one_mulVec]
    rw [← map_map_mulAut, hv', map_conjGL_centreImage, h1]
  have hA : ∀ j, (axisImage (Pi.single j (1 : F))).map
      (conjGL g⁻¹ * φ : MulAut PSLₙ).toMonoidHom = axisImage (Pi.single j 1) := fun j => by
    have h0 : w j ⬝ᵥ v j ≠ 0 := fun h => (hinc j j).1 h rfl
    have h1 : w j ᵥ* B = (w j ⬝ᵥ v j) • Pi.single j 1 := by
      ext i
      change w j ⬝ᵥ v i = _
      rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [(hinc i j).2 hij]; simp [hij]
    have h2 : (w j ᵥ* B) ᵥ* (g⁻¹).val = w j := by
      rw [vecMul_vecMul, ← hgB, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
    rw [← map_map_mulAut, hw', map_conjGL_axisImage _ _ _ h2, h1, axisImage_smul h0]
  refine ⟨g⁻¹, fun {i j} hij c => exists_eq_transvection hij ringChar_ne_zero_of_finite ?_ ?_⟩
  · rw [← hC, transvection_eq_rankOne]
    refine ⟨_, mem_centreImage.2 ⟨c • Pi.single j 1, ?_, congrArg _ (Subtype.ext ?_)⟩, rfl⟩
    · simp [hij.symm]
    · rw [coe_rankOne, coe_rankOne, vecMulVec_smul, ← smul_vecMulVec, ← Pi.single_smul, smul_eq_mul,
        mul_one]
  · rw [← hA, transvection_eq_rankOne]
    exact ⟨_, mem_axisImage.2 ⟨_, _, rfl⟩, rfl⟩

/-- An automorphism that keeps the family of the groups `centreImage`. -/
theorem KeepsCentres.exists_eq (hn : 3 ≤ Fintype.card n) {φ : MulAut PSLₙ} (h : KeepsCentres φ) :
    ∃ (g : GLₙ) (σ : F ≃+* F), φ = conjGL g * mapAut σ := by
  classical
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have : Fact (ringChar F).Prime :=
    ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right ringChar_ne_zero_of_finite⟩
  obtain ⟨g, hg⟩ := h.exists_conjGL hn
  set ψ : MulAut PSLₙ := conjGL g * φ with hψ
  choose α' hα' using @hg
  let α : n → n → F → F := fun i j c => if hij : i ≠ j then α' hij c else 0
  have hα : ∀ {i j} (hij : i ≠ j) c,
      ψ ((Matrix.SpecialLinearGroup.transvection hij c : SLₙ) : PSLₙ) =
        (Matrix.SpecialLinearGroup.transvection hij (α i j c) : SLₙ) := fun hij c => by
    rw [hα', show α _ _ c = α' hij c from dite_eq_left hij]
  have htinj : ∀ {i j} (hij : i ≠ j) {c c' : F},
      ((Matrix.SpecialLinearGroup.transvection hij c : SLₙ) : PSLₙ) =
        (Matrix.SpecialLinearGroup.transvection hij c' : SLₙ) → c = c' := fun hij c c' h => by
    rw [transvection_eq_rankOne, transvection_eq_rankOne] at h
    have := eq_of_mk_eq_mk (p := ringChar F) (rankOne_pow _) (rankOne_pow _) h
    exact transvection_injective hij ((transvection_eq_rankOne hij c).trans
      (this.trans (transvection_eq_rankOne hij c').symm))
  obtain ⟨d, σ, hd, hσ⟩ := exists_diagonal_ringEquiv hn (α := α)
    (fun hij x y => htinj hij (by
      rw [← hα, transvection_add, transvection_add, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        map_mul, hα, hα]))
    (fun hij x y h => htinj hij (ψ.injective (by rw [hα, hα, h])))
    (fun {i j k} hij hjk hik x y => htinj hik (by
      have h1 := congrArg (fun A : SLₙ => ψ A)
        (transvection_mul_transvection_eq_mul_mul hij hjk hik x y)
      simp only [QuotientGroup.mk_mul, map_mul, hα] at h1
      rw [← QuotientGroup.mk_mul, transvection_mul_transvection_eq_mul_mul hij hjk hik,
        QuotientGroup.mk_mul, QuotientGroup.mk_mul] at h1
      exact (mul_left_cancel h1).symm))
  let D : GLₙ := GeneralLinearGroup.mkOfDetNeZero (diagonal d) (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hd i)
  have hDt : ∀ {i j} (hij : i ≠ j) c,
      conjGL D ((Matrix.SpecialLinearGroup.transvection hij c : SLₙ) : PSLₙ) =
        (Matrix.SpecialLinearGroup.transvection hij (d i * c * (d j)⁻¹) : SLₙ) := fun hij c => by
    refine conjGL_mk D _ _ ?_
    change diagonal d * _ = _ * diagonal d
    rw [transvection_coe, transvection_coe]
    rw [mul_add, add_mul, mul_one, one_mul]
    congr 1
    ext k l
    rw [diagonal_mul, mul_diagonal, Matrix.single_apply, Matrix.single_apply]
    split_ifs with h1
    · rw [← h1.1, ← h1.2, mul_assoc, inv_mul_cancel₀ (hd _), mul_one]
    · simp
  have key : ψ = conjGL D * mapAut σ := by
    have h1 : ψ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center SLₙ)) =
        (conjGL D * mapAut σ : MulAut PSLₙ).toMonoidHom.comp (QuotientGroup.mk' _) := by
      refine MonoidHom.eq_of_eqOn_dense closure_range_toSpecialLinearGroup_eq_top_of_field ?_
      rintro _ ⟨t, rfl⟩
      change ψ ((Matrix.SpecialLinearGroup.transvection t.hij t.c : SLₙ) : PSLₙ) =
        conjGL D (mapAut σ ((Matrix.SpecialLinearGroup.transvection t.hij t.c : SLₙ) : PSLₙ))
      rw [hα, hσ t.hij, mapAut_mk, map_transvection, hDt]
      rfl
    ext x
    induction x using QuotientGroup.induction_on with
    | H A => exact DFunLike.congr_fun h1 A
  refine ⟨g⁻¹ * D, σ, ?_⟩
  rw [map_mul, mul_assoc, ← key, hψ, map_inv, inv_mul_cancel_left]

/-- **The automorphisms of `PSL(n, F)`**, `n ≥ 3`, `F` a finite field: an automorphism of `F` on the
entries, then possibly the inverse transpose, then the conjugation by an element of `GL(n, F)`. -/
theorem exists_eq_conjGL_mul_mapAut_or (hn : 3 ≤ Fintype.card n) (φ : MulAut PSLₙ) :
    ∃ (g : GLₙ) (σ : F ≃+* F), φ = conjGL g * mapAut σ ∨ φ = conjGL g * dualAut * mapAut σ := by
  rcases keepsCentres_or hn φ with h | h
  · obtain ⟨g, σ, h⟩ := h.exists_eq hn
    exact ⟨g, σ, .inl h⟩
  · obtain ⟨g, σ, h⟩ := h.exists_eq hn
    refine ⟨GeneralLinearGroup.inverseTranspose g, σ, .inr ?_⟩
    rw [← dualAut_mul_conjGL, mul_assoc, ← h, ← mul_assoc, dualAut_mul_self, one_mul]

/-- The order of the group of automorphisms of `PSL(n, F)`, `n ≥ 3`, divides
`2 |SL(n, F)| |Aut F|`. -/
theorem card_mulAut_dvd_two_mul (hn : 3 ≤ Fintype.card n) :
    Nat.card (MulAut PSLₙ) ∣ 2 * Nat.card SLₙ * Nat.card (F ≃+* F) := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hfin : Finite (MulAut PSLₙ) :=
    Finite.of_injective _ (DFunLike.coe_injective (F := MulAut PSLₙ))
  let N := (conjGL (n := n) (F := F)).range
  have hmap : ∀ (σ : F ≃+* F) (g : GLₙ), mapAut σ * conjGL g * (mapAut σ)⁻¹ ∈ N := fun σ g =>
    ⟨GeneralLinearGroup.map σ.toRingHom g, by rw [mapAut_mul_conjGL, mul_inv_cancel_right]⟩
  have hdual : ∀ g : GLₙ, dualAut * conjGL g * dualAut⁻¹ ∈ N := fun g =>
    ⟨GeneralLinearGroup.inverseTranspose g, by rw [dualAut_mul_conjGL, mul_inv_cancel_right]⟩
  have hN : N.Normal := ⟨by
    rintro _ ⟨g, rfl⟩ φ
    obtain ⟨h, σ, rfl | rfl⟩ := exists_eq_conjGL_mul_mapAut_or hn φ
    · obtain ⟨g', hg'⟩ := hmap σ g
      refine ⟨h * g' * h⁻¹, ?_⟩
      rw [map_mul, map_mul, map_inv, hg']
      group
    · obtain ⟨g', hg'⟩ := hmap σ g
      obtain ⟨g'', hg''⟩ := hdual g'
      refine ⟨h * g'' * h⁻¹, ?_⟩
      rw [map_mul, map_mul, map_inv, hg'', hg']
      group⟩
  -- the quotient is an image of the product of a group of order at most 2 and of `Aut F`
  have h1 : N.index ∣ 2 * Nat.card (F ≃+* F) := by
    let D := Subgroup.zpowers (dualAut : MulAut PSLₙ)
    let f : D × (F ≃+* F) →* MulAut PSLₙ := MonoidHom.noncommCoprod D.subtype mapAut
      (by
        rintro ⟨_, m, rfl⟩ σ
        exact (show Commute (dualAut : MulAut PSLₙ) (mapAut σ) from
          dualAut_mul_mapAut σ).zpow_left m)
    have h2 : N.index ∣ Nat.card (D × (F ≃+* F)) := by
      refine Subgroup.card_dvd_of_surjective (f := (QuotientGroup.mk' N).comp f) fun y => ?_
      obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective N y
      have h2 : ∀ h : GLₙ, QuotientGroup.mk' N (conjGL h) = 1 := fun h =>
        (QuotientGroup.eq_one_iff _).2 ⟨h, rfl⟩
      obtain ⟨h, σ, rfl | rfl⟩ := exists_eq_conjGL_mul_mapAut_or hn φ
      · refine ⟨(1, σ), ?_⟩
        rw [map_mul, h2, one_mul, MonoidHom.comp_apply]
        congr 1
      · refine ⟨(⟨dualAut, Subgroup.mem_zpowers _⟩, σ), ?_⟩
        rw [mul_assoc, map_mul, h2, one_mul, MonoidHom.comp_apply]
        congr 1
    rw [Nat.card_prod, Nat.card_zpowers] at h2
    exact h2.trans (Nat.mul_dvd_mul_right (orderOf_dvd_of_pow_eq_one (by
      rw [sq, dualAut_mul_self])) _)
  -- the scalar matrices act trivially
  have h2 : Nat.card N ∣ Nat.card SLₙ := by
    have h3 : Nat.card Fˣ ∣ Nat.card (conjGL (n := n) (F := F)).ker := by
      let s : Fˣ →* (conjGL (n := n) (F := F)).ker :=
        (GeneralLinearGroup.scalar n).codRestrict _ fun u => conjGL_scalar u
      refine Subgroup.card_dvd_of_injective s fun u v h => ?_
      have := congrArg (fun g : (conjGL (n := n) (F := F)).ker =>
        (g : GLₙ).val (Classical.arbitrary n) (Classical.arbitrary n)) h
      change (GeneralLinearGroup.scalar n u).val _ _ =
        (GeneralLinearGroup.scalar n v).val _ _ at this
      exact Units.ext (by simpa using this)
    have h4 := Subgroup.card_mul_index (conjGL (n := n) (F := F)).ker
    have h5 : Nat.card SLₙ * Nat.card Fˣ = Nat.card GLₙ :=
      card_SL_mul_card_units
    rw [Subgroup.index_ker, ← h5] at h4
    obtain ⟨k, hk⟩ := h3
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Fˣ)) ?_⟩
    rw [mul_comm (Nat.card Fˣ) (Nat.card SLₙ), ← h4, hk]
    ring
  rw [← N.card_mul_index, mul_assoc, mul_left_comm]
  exact mul_dvd_mul h2 h1

end Matrix.ProjectiveSpecialLinearGroup
