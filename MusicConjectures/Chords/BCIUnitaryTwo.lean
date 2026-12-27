module

public import MusicConjectures.Chords.BCIUnitary
public import MusicConjectures.Chords.BCIUnitaryFlag

/-!
# The statement on one simple group: the unitary groups, with those over the field with 4 elements

The statement `SimplePrimeOnce T n`, `n > 4`, is proved for the image `T`, modulo scalars, of a
unitary group `Γ` of dimension `N ≥ 3` over a finite field `K`, with the exception of `N = 3`,
`|K| = 4`, a solvable group (`simplePrimeOnce_of_isUnitaryGroup_all`). For more than 4 elements it is
`simplePrimeOnce_of_isUnitaryGroup` (`BCIUnitary.lean`). Here `|K| = 4`, so that `T` is `PSU(N, 2)`.

*Proof for `N ≥ 5`* (`simplePrimeOnce_of_isUnitaryGroup_of_five_le`). The plan is that of
`BCIUnitary.lean`, with the group `P` of a flag, of two isotropic vectors `v` and `v₁`, in place of
`Q v`. As 8 does not divide `n`, the 2-group `P` has an orbit of at most 4 points. So the stabiliser
`H` of some point meets `P` in a subgroup of index at most `4 = |K|`, has the transvections with
centre `v`, and has an element of large prime order: it is `Γ` (`BCIUnitaryFlag.lean`).

*Proof for `N = 4`* (`simplePrimeOnce_of_isUnitaryGroup_four`). There are 135 isotropic vectors other
than 0. No prime `r` as above exists.

* If 4 does not divide `n`, some `Q v` has an orbit of at most 2 points. So the stabiliser `H` of
  some point has the transvections with centre `v` and many elements of `Q v`. If an element of `H`
  maps `v` to a vector not orthogonal to `v`, `H = Γ`. If not, the images of `v` by `H` span a
  totally isotropic space of dimension `d = 1` or 2, kept by `H`; then 135 divides `n (4 ^ d - 1)`
  (`IsUnitaryGroup.card_isotropic_dvd`), and 9 divides `n`: a contradiction.
* If 4 divides `n`, the order of `Γ`, which divides that of `GL(4, 4)` and is not a multiple of 7
  (`not_seven_dvd_card`), leaves 12, 20, 60, 68, 204, 340 and 1020. But `n - 1` divides the order of
  the 2-transitive group `G`, and has a prime factor 11, 19, 59, 67, 29, 113 or 1019, which divides
  neither the order of `Γ` nor the index of `T` in `G`.
-/

@[expose] public section

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}
  {h : V →ₛₗ[σ] V →ₗ[K] K}

/-- In dimension at least 4, isotropic vectors `v`, `u` with `h (v, u) = 1`, and an isotropic vector
`v₁` other than 0 orthogonal to both. -/
theorem IsUnitaryForm.exists_isotropic_pair [Finite K] [FiniteDimensional K V]
    (hU : IsUnitaryForm h) (hdim : 4 ≤ Module.finrank K V) : ∃ v u v₁ : V, v ≠ 0 ∧ h v v = 0 ∧
      h u u = 0 ∧ h v u = 1 ∧ v₁ ≠ 0 ∧ h v₁ v₁ = 0 ∧ h v v₁ = 0 ∧ h u v₁ = 0 := by
  obtain ⟨v, hv, hvv⟩ := hU.exists_isotropic_ne_zero (by omega)
  obtain ⟨u, hvu, huu⟩ := hU.exists_eq_one hv hvv
  have hWd := hU.finrank_ker_inf_ker hvv huu hvu
  obtain ⟨v₁, hv₁, hvv₁⟩ :=
    (hU.isUnitaryForm_domRestrict hvv huu hvu).exists_isotropic_ne_zero (by omega)
  exact ⟨v, u, v₁.1, hv, hvv, huu, hvu, fun h0 => hv₁ (Subtype.ext h0), hvv₁, v₁.2.1, v₁.2.2⟩

/-- A vector `v₁ ≠ 0` orthogonal to `u` is not a multiple of `v`, if `h (v, u) = 1`. -/
theorem IsUnitaryForm.ne_smul (hU : IsUnitaryForm h) {v u v₁ : V} (hvu : h v u = 1) (hv₁ : v₁ ≠ 0)
    (huv₁ : h u v₁ = 0) (c : K) : v₁ ≠ c • v := by
  rintro rfl
  rw [map_smul, smul_eq_mul, hU.skew v u, hvu, map_one, mul_neg, mul_one, neg_eq_zero] at huv₁
  exact hv₁ (by rw [huv₁, zero_smul])

/-- In dimension at least 5, two isotropic vectors `v`, `v₁`, orthogonal and independent, such that
the vectors orthogonal to both are not all orthogonal to each other. -/
theorem IsUnitaryForm.exists_flag [Finite K] [FiniteDimensional K V] (hU : IsUnitaryForm h)
    (hdim : 5 ≤ Module.finrank K V) : ∃ v v₁ : V, v ≠ 0 ∧ h v v = 0 ∧ h v₁ v₁ = 0 ∧ h v v₁ = 0 ∧
      (∀ c : K, v₁ ≠ c • v) ∧
        ∃ e e', h v e = 0 ∧ h v₁ e = 0 ∧ h v e' = 0 ∧ h v₁ e' = 0 ∧ h e' e ≠ 0 := by
  obtain ⟨v, u, v₁, hv, hvv, huu, hvu, hv₁, hvv₁, hvv₁', huv₁⟩ :=
    hU.exists_isotropic_pair (by omega)
  have hW := hU.isUnitaryForm_domRestrict hvv huu hvu
  have hWd := hU.finrank_ker_inf_ker hvv huu hvu
  obtain ⟨u₁, hvu₁, huu₁⟩ := hW.exists_eq_one (v := ⟨v₁, hvv₁', huv₁⟩)
    (fun h0 => hv₁ (congrArg Subtype.val h0)) hvv₁
  have hW' := hW.isUnitaryForm_domRestrict (v := ⟨v₁, hvv₁', huv₁⟩) hvv₁ huu₁ hvu₁
  have hWd' := hW.finrank_ker_inf_ker (v := ⟨v₁, hvv₁', huv₁⟩) hvv₁ huu₁ hvu₁
  have hpos : ∀ {a b : ℕ}, a + 2 = b → 3 ≤ b → 0 < a := by omega
  obtain ⟨e, he⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (hpos hWd' (by omega))
  obtain ⟨e', hee⟩ := hW'.nondeg e he
  exact ⟨v, v₁, hv, hvv, hvv₁, hvv₁', hU.ne_smul hvu hv₁ huv₁, e.1.1, e'.1.1, e.1.2.1, e.2.1,
    e'.1.2.1, e'.2.1, hU.ne_zero_symm hee⟩

end LinearMap

namespace OrbitCover.Squarefree

open LinearMap LinearMap.IsUnitaryGroup

universe u

theorem charP_two_of_card_eq_four {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 4) :
    CharP K 2 := by
  have := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := CharP.exists K
  obtain ⟨m, hpp, hm⟩ := FiniteField.card K p
  rw [← Nat.card_eq_fintype_card, hK] at hm
  have h1 : p ∣ 2 ^ 2 := by
    rw [show 2 ^ 2 = p ^ (m : ℕ) from hm]; exact dvd_pow_self p m.pos.ne'
  exact (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h1) ▸ hp

/-- **The statement for a unitary group of dimension at least 5 over the field with 4 elements**,
modulo scalars. -/
theorem simplePrimeOnce_of_isUnitaryGroup_of_five_le {K : Type*} [Field K] [Finite K] {σ : K →+* K}
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {h : V →ₛₗ[σ] V →ₗ[K] K} {Γ : Subgroup (V ≃ₗ[K] V)} (hU : IsUnitaryForm h)
    (hΓ : IsUnitaryGroup h Γ) (hK : Nat.card K = 4) (hdim : 5 ≤ Module.finrank K V) {T : Type}
    [Group T] [Nontrivial T] (τ : Γ →* T) (hτ : Function.Surjective τ)
    (hker : ∀ g ∈ τ.ker, ∃ c : K, ∀ x, g.1 x = c • x) {n : ℕ} (hn : AlmostSquarefree n) :
    SimplePrimeOnce T n := by
  have : Finite V := Module.finite_of_finite K
  have : Finite Γ := Finite.of_injective (fun g : Γ => (g.1 : V → V)) fun g k hgk =>
    Subtype.ext (LinearEquiv.ext (congrFun hgk))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := charP_two_of_card_eq_four hK
  obtain ⟨f, r, hf0, hKf, hr, hrp, hr2, hrΓ, hri⟩ :=
    hΓ.exists_prime_dvd_card hU (by omega) (fun _ => hdim) 2
  obtain ⟨v, v₁, hv, hvv, hv₁, hvv₁, hind, hE⟩ := hU.exists_flag hdim
  refine simplePrimeOnce_of_stabilizer_eq_top τ hτ hn hr hr2 hrΓ
    (fun π hτπ _ hcent => hΓ.not_dvd_index_range π (fun g hg => hker g (hτπ g hg)) 2 hU (by omega)
      hcent hv hvv hr hrp fun i hi hi' => hri i hi ?_)
    fun {X} _ _ _ hcard hrH => ?_
  · rw [hKf, ← pow_mul] at hi'
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1 hi'
  -- a small orbit of the group of the flag
  let R : Subgroup Γ := unitaryRadical h Γ v₁ ⊓ MulAction.stabilizer Γ v
  have hP : IsPGroup 2 (R ⊔ unitaryRadical h Γ v : Subgroup Γ) :=
    IsPGroup.to_sup_of_normal_right' ((hΓ.isPGroup_unitaryRadical 2 v₁).to_le inf_le_left)
      (hΓ.isPGroup_unitaryRadical 2 v) fun g hg => by
        have h1 : ∀ g ∈ R, ∀ e ∈ unitaryRadical h Γ v, g * e * g⁻¹ ∈ unitaryRadical h Γ v :=
          fun g hg e he => hΓ.conj_mem_unitaryRadical one_ne_zero
            ((show g.1 v = v from hg.2).trans (one_smul K v).symm) he
        refine Subgroup.mem_normalizer_iff.2 fun e => ⟨h1 g hg e, fun he => ?_⟩
        have h2 := h1 g⁻¹ (R.inv_mem hg) _ he
        convert h2 using 1
        group
  set P := R ⊔ unitaryRadical h Γ v with hPdef
  have hQP : unitaryRadical h Γ v ≤ P := le_sup_right
  obtain ⟨x, j, hj3, hj⟩ := hP.exists_index_stabilizer (X := X) (m := 3) (by rw [hcard]; exact hn.1)
  obtain ⟨M, hM2, hMH⟩ := hP.exists_commutator_mem hj (by omega)
  refine ⟨x, ?_⟩
  obtain ⟨⟨A, hAH⟩, hA⟩ := @exists_prime_orderOf_dvd_card' _ _ _ r ⟨hr⟩ (hrH x)
  have hA' : orderOf A = r := (Subgroup.orderOf_mk A hAH).symm.trans hA
  refine hΓ.eq_top_of_flag hU hv₁ hvv₁ hind hE (P := P) ⟨hv, hvv, fun s hs t ht => ?_⟩ hQP
    (fun g hg hgv => (le_sup_left : R ≤ P) ⟨hg, hgv⟩) ?_ fun m hm hmm => ?_
  · refine hΓ.transvection_mem_of_commutator hU ?_ hv hvv
      (M := M.map P.subtype ⊓ unitaryRadical h Γ v) inf_le_right ?_ ?_ hs ht
    · rw [hK]
      exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num)
        (show 2 ≤ Module.finrank K V - 2 by omega))
    · intro g hg k hk hgM hkM
      exact ⟨⟨_, hM2 ⟨g, hQP hg⟩ ⟨k, hQP hk⟩ (fun h1 => hgM ⟨⟨_, h1, rfl⟩, hg⟩)
        fun h1 => hkM ⟨⟨_, h1, rfl⟩, hk⟩, rfl⟩,
          Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hk⟩
    · rintro _ ⟨⟨g, hg, rfl⟩, -⟩ _ ⟨⟨k, hk, rfl⟩, -⟩
      exact hMH g hg k hk
  · intro e he heq g hg
    let F : K → P ⧸ MulAction.stabilizer P x := fun a => QuotientGroup.mk ⟨e a, he a⟩
    have hF : Function.Injective F := fun a b hab =>
      heq a b (show _ ∈ _ from QuotientGroup.eq (s := MulAction.stabilizer P x)
        (a := ⟨e a, he a⟩) (b := ⟨e b, he b⟩) |>.1 hab)
    have hF' := hF.bijective_of_nat_card_le (by
      change (MulAction.stabilizer P x).index ≤ _
      rw [hj, hK]
      exact Nat.pow_le_pow_right two_pos (show j ≤ 2 by omega))
    obtain ⟨a, ha⟩ := hF'.2 (QuotientGroup.mk ⟨g, hg⟩)
    exact ⟨a, (show _ ∈ _ from QuotientGroup.eq (s := MulAction.stabilizer P x)
      (a := ⟨e a, he a⟩) (b := ⟨g, hg⟩) |>.1 ha)⟩
  · obtain ⟨i, hi⟩ := hΓ.exists_pow_apply_ne_zero hU (by omega) hm hKf hr hrp hri
      (hA' ▸ pow_orderOf_eq_one A) fun h1 => hr.one_lt.ne (by rw [← hA', h1, orderOf_one])
    exact ⟨A ^ i, Subgroup.pow_mem _ hAH i, hi⟩

/-! ### Dimension 4 -/

/-- The orders exclude a multiple of 4 for `PSU(4, 2)`. -/
theorem false_of_dvd_card_psu_four_two {n : ℕ} (hn : AlmostSquarefree n) (h4 : 4 < n)
    (h4n : 4 ∣ n) (h7 : ¬ 7 ∣ n) (hnT : n ∣ 2 ^ 12 * (3 ^ 5 * (5 ^ 2 * (17 * 7))))
    (hi : ∀ r ∈ [11, 19, 59, 67, 29, 113, 1019], ¬ r ∣ n - 1) : False := by
  have hc : Nat.Coprime n 7 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7).symm
  have h2 : n ∣ 2 ^ 12 * (3 ^ 5 * (5 ^ 2 * 17)) := hc.dvd_of_dvd_mul_right
    (show n ∣ 2 ^ 12 * (3 ^ 5 * (5 ^ 2 * 17)) * 7 by simpa only [mul_assoc] using hnT)
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 h2
  obtain ⟨c, d, hc', hd, rfl⟩ := (Nat.dvd_mul).1 hb
  obtain ⟨e, w, he, hw, rfl⟩ := (Nat.dvd_mul).1 hd
  obtain ⟨x, hx, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha
  obtain ⟨y, hy, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hc'
  obtain ⟨z, hz, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 he
  have hx3 : x < 3 := by
    by_contra! h
    exact hn.1 ((pow_dvd_pow 2 h).mul_right _)
  have hy2 : y < 2 := by
    by_contra! h
    exact hn.2 3 Nat.prime_three (by norm_num) (((pow_dvd_pow 3 h).mul_right _).mul_left _)
  have hz2 : z < 2 := by
    by_contra! h
    exact hn.2 5 Nat.prime_five (by norm_num)
      ((((pow_dvd_pow 5 h).mul_right _).mul_left _).mul_left _)
  simp only [List.forall_mem_cons] at hi
  rcases (Nat.dvd_prime (by norm_num)).1 hw with rfl | rfl <;> interval_cases x <;>
    interval_cases y <;> interval_cases z <;> omega

section Four

variable {K : Type*} [Field K] [Finite K] {σ : K →+* K} {V : Type u} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {h : V →ₛₗ[σ] V →ₗ[K] K} {Γ : Subgroup (V ≃ₗ[K] V)}

/-- The number of isotropic vectors in dimension 4 over the field with 4 elements. -/
theorem card_isotropic_four (hU : IsUnitaryForm h) (hK : Nat.card K = 4)
    (hdim : Module.finrank K V = 4) : Nat.card {x : V // h x x = 0} = 136 := by
  have h1 := IsUnitaryForm.card_isotropic 4 V h hU hdim
  have h2 : Nat.card {a : K // σ a = a} = 2 := by
    have h3 := hU.card_fixed
    rw [hK] at h3
    exact (Nat.pow_left_injective two_ne_zero (h3.symm.trans (by norm_num) : _ ^ 2 = 2 ^ 2))
  rw [h2] at h1
  norm_num at h1
  omega

/-- The order of a group of linear maps in dimension 4 over the field with 4 elements. -/
theorem card_dvd_of_finrank_four (Γ : Subgroup (V ≃ₗ[K] V)) (hK : Nat.card K = 4)
    (hdim : Module.finrank K V = 4) :
    Nat.card Γ ∣ 2 ^ 12 * (3 ^ 5 * (5 ^ 2 * (17 * 7))) := by
  have := Fintype.ofFinite K
  let b := (Module.finBasisOfFinrankEq K V hdim).equivFun
  have h1 : Nat.card (V ≃ₗ[K] V) = Nat.card (Matrix.GeneralLinearGroup (Fin 4) K) :=
    Nat.card_congr (((LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm.trans
      (LinearMap.GeneralLinearGroup.congrLinearEquiv b)).trans
        Matrix.GeneralLinearGroup.toLin.symm).toEquiv
  have h2 := Subgroup.card_subgroup_dvd_card Γ
  rw [h1, Matrix.card_GL_field, ← Nat.card_eq_fintype_card, hK] at h2
  exact h2.trans (dvd_of_eq (by simp [Fin.prod_univ_succ]))

/-- In dimension 4 over the field with 4 elements, a unitary group has no element of order 7: it
would fix `4 ^ d` vectors, of which 3 modulo 7 are isotropic. -/
theorem not_seven_dvd_card (hU : IsUnitaryForm h) (hΓ : IsUnitaryGroup h Γ) (hK : Nat.card K = 4)
    (hdim : Module.finrank K V = 4) : ¬ 7 ∣ Nat.card Γ := by
  classical
  intro h7
  have : Finite V := Module.finite_of_finite K
  have : Finite Γ := Finite.of_injective (fun g : Γ => (g.1 : V → V)) fun g k hgk =>
    Subtype.ext (LinearEquiv.ext (congrFun hgk))
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨A, hA⟩ := exists_prime_orderOf_dvd_card' 7 h7
  let F : Submodule K V := LinearMap.ker (A.1.toLinearMap - LinearMap.id)
  have hF : ∀ x, x ∈ F ↔ A.1 x = x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  -- the number of fixed vectors in a set that is kept
  have key : ∀ s : Set V, (∀ x ∈ s, A.1 x ∈ s) →
      Nat.card s ≡ Nat.card (s ∩ F : Set V) [MOD 7] := by
    intro s hs
    have := Fintype.ofFinite s
    let f : s → s := fun x => ⟨A.1 x.1, hs _ x.2⟩
    have hf : ∀ (m : ℕ) (x : s), (f^[m] x).1 = (A ^ m).1 x.1 := fun m x => by
      rw [coe_pow_apply]
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply,
          Function.comp_apply, ← ih]
    have h1 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 7) (n := 1) (funext fun x =>
      Subtype.ext (by rw [hf, pow_one, ← hA, pow_orderOf_eq_one]; rfl))
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h1
    refine h1.trans (congrArg (· % 7) (Nat.card_congr ?_))
    exact
      { toFun := fun x => ⟨x.1.1, x.1.2, (hF _).2 (congrArg Subtype.val x.2)⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext ((hF _).1 x.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hFc : Nat.card F = 4 ^ Module.finrank K F := by
    rw [Module.natCard_eq_pow_finrank (K := K), hK]
  have h1 := key Set.univ fun _ _ => Set.mem_univ _
  rw [Set.univ_inter, Nat.card_univ, Module.natCard_eq_pow_finrank (K := K), hK, hdim] at h1
  change _ ≡ Nat.card F [MOD 7] at h1
  have h2 := key {x | h x x = 0} fun x hx => (hΓ.apply_apply A x x).trans hx
  change Nat.card {x : V // h x x = 0} ≡ _ [MOD 7] at h2
  rw [card_isotropic_four hU hK hdim] at h2
  rw [hFc] at h1
  have hd : Module.finrank K F ≤ 4 := hdim ▸ F.finrank_le
  have hd' : Module.finrank K F = 1 ∨ Module.finrank K F = 4 := by
    generalize Module.finrank K F = d at h1 hd
    interval_cases d <;> revert h1 <;> decide
  rcases hd' with hd' | hd'
  · -- the fixed vectors are the multiples of an isotropic one
    obtain ⟨v, ⟨hvv, hvF⟩, hv⟩ : ∃ v ∈ ({x | h x x = 0} ∩ F : Set V), v ≠ 0 := by
      by_contra! hc
      have h3 : Nat.card ({x | h x x = 0} ∩ F : Set V) = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun x y => Subtype.ext ((hc _ x.2).trans (hc _ y.2).symm)⟩,
          ⟨⟨0, map_zero _, F.zero_mem⟩⟩⟩
      rw [h3] at h2
      revert h2; decide
    have h3 : ({x | h x x = 0} ∩ F : Set V) = F := by
      refine Set.inter_eq_right.2 fun x hx => ?_
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨v, hvF⟩ : F)
        fun h0 => hv (congrArg Subtype.val h0)).1 hd' ⟨x, hx⟩
      have h4 : c • v = x := congrArg Subtype.val hc
      have h5 : h v v = 0 := hvv
      change h x x = 0
      rw [← h4, map_smul, map_smulₛₗ, LinearMap.smul_apply, h5, smul_zero, smul_zero]
    rw [h3] at h2
    change _ ≡ Nat.card F [MOD 7] at h2
    rw [hFc, hd'] at h2
    revert h2; decide
  · have h3 : F = ⊤ := Submodule.eq_top_of_finrank_eq (hd'.trans hdim.symm)
    have h4 : A = 1 := Subtype.ext (LinearEquiv.ext fun x => (hF x).1 (h3 ▸ Submodule.mem_top))
    rw [h4, orderOf_one] at hA
    norm_num at hA

/-- **The statement for a unitary group of dimension 4 over the field with 4 elements**, modulo
scalars. -/
theorem simplePrimeOnce_of_isUnitaryGroup_four (hU : IsUnitaryForm h) (hΓ : IsUnitaryGroup h Γ)
    (hK : Nat.card K = 4) (hdim : Module.finrank K V = 4) {T : Type} [Group T] [Nontrivial T]
    (τ : Γ →* T) (hτ : Function.Surjective τ)
    (hker : ∀ g ∈ τ.ker, ∃ c : K, ∀ x, g.1 x = c • x) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 < n) : SimplePrimeOnce T n := by
  have : Finite V := Module.finite_of_finite K
  have : Finite Γ := Finite.of_injective (fun g : Γ => (g.1 : V → V)) fun g k hgk =>
    Subtype.ext (LinearEquiv.ext (congrFun hgk))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := charP_two_of_card_eq_four hK
  obtain ⟨v, hv, hvv⟩ := hU.exists_isotropic_ne_zero (by omega)
  refine simplePrimeOnce_of_forall_mulAction τ hτ
    fun {G} _ _ π {X} _ _ _ _ hτπ hN hcent hcard hnn _ _ _ => ?_
  have hidx : ∀ x : X, (MulAction.stabilizer Γ x).index = n := fun x => by
    rw [MulAction.index_stabilizer_of_transitive, hcard]
  have hΓc := card_dvd_of_finrank_four Γ hK hdim
  by_cases h4n : 4 ∣ n
  · -- the orders
    exfalso
    obtain ⟨x⟩ := ‹Nonempty X›
    have hnΓ : n ∣ Nat.card Γ := hidx x ▸ Subgroup.index_dvd_card _
    refine false_of_dvd_card_psu_four_two hn h4 h4n
      (fun h7 => not_seven_dvd_card hU hΓ hK hdim (h7.trans hnΓ)) (hnΓ.trans hΓc) fun r hr hrn => ?_
    have h1 : r ∣ Nat.card G := hrn.trans ((Dvd.intro_left _ rfl).trans hnn)
    rw [← π.range.card_mul_index] at h1
    have h2 : r.Prime ∧ ¬ r ∣ 2 ^ 12 * (3 ^ 5 * (5 ^ 2 * (17 * 7))) ∧ ¬ r ∣ 2 ∧
        ∀ i, 0 < i → i < 6 → ¬ r ∣ 2 ^ i - 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by norm_num, by norm_num, fun i h1 h2 => by
          interval_cases i <;> norm_num⟩
    obtain ⟨hrp, hr1, hr2, hri⟩ := h2
    refine (hrp.dvd_mul.1 h1).elim
      (fun h3 => hr1 ((h3.trans (Subgroup.card_range_dvd π)).trans hΓc))
      (hΓ.not_dvd_index_range π (fun g hg => hker g (hτπ g hg)) 2 hU (by omega) hcent hv hvv hrp hr2
        fun i hi hi' => hri i hi ?_)
    rw [hK, hdim, show 4 ^ (4 - 1) = 2 ^ 6 by norm_num] at hi'
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1 hi'
  -- a small orbit of `Q v`
  have hQ := hΓ.isPGroup_unitaryRadical 2 v
  obtain ⟨x, j, hj2, hj⟩ := hQ.exists_index_stabilizer (X := X) (m := 2) (by rw [hcard]; exact h4n)
  obtain ⟨M, hM2, hMH⟩ := hQ.exists_commutator_mem hj (.inl hj2)
  refine ⟨x, ?_⟩
  have hvS : v ∈ centres h (MulAction.stabilizer Γ x) := ⟨hv, hvv, fun s hs t ht => by
    refine hΓ.transvection_mem_of_commutator hU (by rw [hK, hdim]; norm_num) hv hvv
      (M := M.map (Subgroup.subtype _)) ?_ ?_ ?_ hs ht
    · rintro _ ⟨g, -, rfl⟩
      exact g.2
    · intro g hg k hk hgM hkM
      exact ⟨_, hM2 ⟨g, hg⟩ ⟨k, hk⟩ (fun h1 => hgM ⟨_, h1, rfl⟩) fun h1 => hkM ⟨_, h1, rfl⟩, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩
      exact hMH g hg k hk⟩
  by_cases hg : ∃ g ∈ MulAction.stabilizer Γ x, h v (g.1 v) ≠ 0
  · obtain ⟨g, hg, hgv⟩ := hg
    refine hΓ.eq_top_of_mem_centres hU hvS (hΓ.apply_mem_centres hg hvS) hgv fun e he => ?_
    by_contra! hc
    have h1 : Function.Injective fun a : K =>
        (QuotientGroup.mk ⟨e a, he a⟩ :
          unitaryRadical h Γ v ⧸ MulAction.stabilizer (unitaryRadical h Γ v) x) := by
      intro a b hab
      by_contra h2
      exact hc a b h2 (show _ ∈ _ from QuotientGroup.eq (s := MulAction.stabilizer
        (unitaryRadical h Γ v) x) (a := ⟨e a, he a⟩) (b := ⟨e b, he b⟩) |>.1 hab)
    have h2 := Nat.card_le_card_of_injective _ h1
    change _ ≤ (MulAction.stabilizer (unitaryRadical h Γ v) x).index at h2
    rw [hj, hK] at h2
    exact absurd h2 (by interval_cases j <;> norm_num)
  -- the span of the images of `v` is totally isotropic
  exfalso
  push Not at hg
  let L : Submodule K V :=
    Submodule.span K (Set.range fun g : MulAction.stabilizer Γ x => g.1.1 v)
  have hLL : ∀ y ∈ L, ∀ z ∈ L, h y z = 0 := by
    refine hU.eq_zero_of_mem_span ?_
    rintro _ ⟨g, rfl⟩ _ ⟨k, rfl⟩
    have h1 := hg _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ g.2) k.2)
    rw [← hΓ.apply_apply g.1] at h1
    rwa [show g.1.1 ((g.1⁻¹ * k.1).1 v) = k.1.1 v from g.1.1.apply_symm_apply _] at h1
  have hvL : v ∈ L := Submodule.subset_span ⟨1, rfl⟩
  have hLH : ∀ g ∈ MulAction.stabilizer Γ x, ∀ y ∈ L, g.1 y ∈ L := by
    intro g hg y hy
    have h1 : L ≤ L.comap g.1.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨⟨g, hg⟩ * k, rfl⟩
    exact h1 hy
  have hd := hU.finrank_lt_of_forall_eq_zero (by omega) hv hvL hLL
  have hd0 : 0 < Module.finrank K L :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hvL⟩, fun h0 => hv (congrArg Subtype.val h0)⟩
  have h1 := hΓ.card_isotropic_dvd hv hvv (MulAction.stabilizer Γ x) (B := (L : Set V) \ {0})
    (fun y hy => ⟨hy.2, hLL y hy.1 y hy.1⟩)
    (fun y hy c => ⟨L.smul_mem c.1 hy.1, (smul_ne_zero_iff_ne c).2 hy.2⟩)
    fun g hg y hy => ⟨hLH g hg y hy.1, (LinearEquiv.map_ne_zero_iff _).2 hy.2⟩
  have h2 : Nat.card L = 4 ^ Module.finrank K L := by
    rw [Module.natCard_eq_pow_finrank (K := K), hK]
  rw [hidx, card_isotropic_four hU hK hdim, Nat.card_coe_set_eq,
    Set.ncard_sdiff_singleton_of_mem L.zero_mem, ← Nat.card_coe_set_eq] at h1
  change _ ∣ n * (Nat.card L - 1) at h1
  rw [h2] at h1
  rw [hdim] at hd
  refine hn.2 3 Nat.prime_three (by norm_num) ?_
  generalize Module.finrank K L = d at h1 hd hd0
  interval_cases d <;> norm_num at h1 ⊢ <;> omega

/-- **The statement for a unitary group of dimension at least 3**, modulo scalars, with the
exception of dimension 3 over the field with 4 elements, for more than 4 points. -/
theorem simplePrimeOnce_of_isUnitaryGroup_all (hU : IsUnitaryForm h) (hΓ : IsUnitaryGroup h Γ)
    (hdim : 3 ≤ Module.finrank K V) (hK : Nat.card K = 4 → 4 ≤ Module.finrank K V) {T : Type}
    [Group T] [Nontrivial T] (τ : Γ →* T) (hτ : Function.Surjective τ)
    (hker : ∀ g ∈ τ.ker, ∃ c : K, ∀ x, g.1 x = c • x) {n : ℕ} (hn : AlmostSquarefree n)
    (h4 : 4 < n) : SimplePrimeOnce T n := by
  have hq := hU.card_fixed
  set q := Nat.card {a : K // σ a = a}
  have hK1 := Finite.one_lt_card (α := K)
  have hq2 : 2 ≤ q := by
    by_contra! h0
    interval_cases q <;> omega
  rcases hq2.eq_or_lt with h2 | h2
  · have hK4 : Nat.card K = 4 := by rw [hq, ← h2]; norm_num
    rcases (hK hK4).eq_or_lt with h3 | h3
    · exact simplePrimeOnce_of_isUnitaryGroup_four hU hΓ hK4 h3.symm τ hτ hker hn h4
    · exact simplePrimeOnce_of_isUnitaryGroup_of_five_le hU hΓ hK4 h3 τ hτ hker hn
  · exact simplePrimeOnce_of_isUnitaryGroup hU hΓ (by rw [hq]; nlinarith) hdim τ hτ hker hn

end Four

end OrbitCover.Squarefree
