module

public import MusicConjectures.Chords.BCISymplecticTwo
public import MusicConjectures.Chords.BCIUnitaryLie
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Perfect
public import TauCeti.LinearAlgebra.SymplecticGroup.Card

/-!
# The statement on one simple group: `PSp(2 m, q)`, `q` even

The statement `SimplePrimeOnce T n` is proved for `T = PSp(2 m, q)`, `m ≥ 2`, `q` a power of 2, with
no hypothesis, except for `PSp(4, 2)`, which is not simple (`simplePrimeOnce_psp_two`). With the
case of `q` odd (`BCISymplectic.lean`) this is the statement for all the groups `B_2(q)` of the
classification (`simplePrimeOnce_lie_B_two_all`).

For `r ≥ 3` and `q` even, the group `B_r(q)` of the classification is `PSp(2 r, q)`. This is a known
theorem (the orthogonal group of dimension `2 r + 1` in characteristic 2 is the symplectic group of
dimension `2 r`), but Tau Ceti has no proof of it for its group `B_r(q)`. It is the hypothesis
`TypeBEvenSymplectic` of `simplePrimeOnce_lie_B_even` and of
`bciNoteClockConjecture_of_typeBEvenSymplectic`.

*Proof for `q ≥ 4` and `(m, q) ≠ (2, 4)`.* The plan is that of `BCISymplectic.lean`, with `r` a
prime for which 2 has order `2 m f`, `q = 2 ^ f`, and with two changes, both in
`BCISymplecticEvenGroup.lean`.

* `r` does not divide the index of `T` in `G`: this is shown with a Sylow 2-subgroup, for the groups
  of transvections need not be permuted by `G`.
* As 8 does not divide `n`, a 2-subgroup has an orbit of at most 4 points. So the stabiliser of a
  point has the commutators of a subgroup of index 1 or 2 of `flagGroup`, and among them are all the
  transvections with some centre.

*Proof for `PSp(4, 4)`.* The order of `T` is `979200 = 2 ^ 8 * 3 ^ 2 * 5 ^ 2 * 17`, and none of the
primes 17, 19, 29, 59 divides the index of `T` in `G`. So 17 does not divide `n`, and `n` divides
60. As 17 divides the order of `G`, `n` is at least 17: it is 20, 30 or 60. But `n - 1` divides the
order of `G`, which is 2-transitive, and it is 19, 29 or 59.

*Proof for `q = 2`, `m ≥ 3`.* Every automorphism of `T` is inner, so `G = T`
(`BCISymplecticTwo.lean`). As `T` is perfect, `G` has no subgroup of index 2, so its elements are
even permutations. But `G` has a cycle through the `n` points, so `n` is odd. So a Sylow 2-subgroup
fixes a point, and the stabiliser of this point has all the isometries of `siegelGroup ω v`, for
some `v`. If `m ≠ 3`, there is a prime `r` for which 2 has order `2 m`, and `r` divides the order of
the stabiliser, which is then `T`. If `m = 3`, the order of `T` is
`1451520 = 2 ^ 9 * 3 ^ 4 * 5 * 7`: 5 and 7 divide it once, so they do not divide `n`, and `n`
divides 3. This is too small.
-/

@[expose] public section

namespace OrbitCover.Squarefree

open Equiv.Perm LinearMap.BilinForm LinearMap.BilinForm.IsAlt

/-- The orders exclude a number of points for `PSp(4, 4)`. -/
theorem false_of_dvd_card_psp_four_four {n i : ℕ} (hn : AlmostSquarefree n) (h17 : 17 ≤ n)
    (hnT : n ∣ 979200) (hnn : n * (n - 1) ∣ 979200 * i)
    (hi : ∀ r ∈ [17, 19, 29, 59], ¬ r ∣ i) (hsq : 17 ∣ n → 17 ^ 2 ∣ 979200 * i) : False := by
  have h1 : ¬ 17 ∣ n := fun h => by
    have h2 : Nat.Coprime (17 ^ 2) i :=
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 (hi 17 (by simp))).pow_left 2
    exact absurd (h2.dvd_of_dvd_mul_right (hsq h)) (by norm_num)
  have h2 : n ∣ 2 ^ 8 * (3 ^ 2 * 5 ^ 2) := Nat.Coprime.dvd_of_dvd_mul_right
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h1).symm
    (show n ∣ 2 ^ 8 * (3 ^ 2 * 5 ^ 2) * 17 by norm_num; exact hnT)
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 h2
  obtain ⟨c, d, hc, hd, rfl⟩ := (Nat.dvd_mul).1 hb
  obtain ⟨x, hx, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha
  obtain ⟨y, hy, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hc
  obtain ⟨z, hz, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 hd
  have hx3 : x < 3 := by
    by_contra! h
    exact hn.1 ((pow_dvd_pow 2 h).mul_right _)
  have hy2 : y < 2 := by
    by_contra! h
    exact hn.2 3 Nat.prime_three (by norm_num)
      (((pow_dvd_pow 3 h).mul_right _).mul_left _)
  have hz2 : z < 2 := by
    by_contra! h
    exact hn.2 5 Nat.prime_five (by norm_num) (((pow_dvd_pow 5 h).mul_left _).mul_left _)
  have key : ∀ r, r.Prime → r ∈ [17, 19, 29, 59] → ¬ r ∣ 979200 → ¬ r ∣ 979200 * i :=
    fun r hr hr' h3 h4 => (hr.dvd_mul.1 h4).elim h3 (hi r hr')
  have hnn' := (Dvd.intro_left _ rfl).trans hnn
  have h20 : ∀ r, r.Prime → r ∈ [17, 19, 29, 59] → ¬ r ∣ 979200 →
      2 ^ x * (3 ^ y * 5 ^ z) - 1 = r → False := fun r hr hr' h3 h4 => key r hr hr' h3 (h4 ▸ hnn')
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    first
    | (exfalso; revert h17; decide)
    | exact h20 19 (by norm_num) (by simp) (by norm_num) rfl
    | exact h20 29 (by norm_num) (by simp) (by norm_num) rfl
    | exact h20 59 (by norm_num) (by simp) (by norm_num) rfl

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ω : LinearMap.BilinForm K V}

/-- **The statement for the isometry group of an alternating form**, in characteristic 2 and
dimension at least 4, for a field with at least 4 elements. -/
theorem simplePrimeOnce_of_isometryGroup_two (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (h2 : (2 : K) = 0) (hdim : 4 ≤ Module.finrank K V) (hK : 4 ≤ Nat.card K)
    (hΓ : Module.finrank K V = 4 → Nat.card K = 4 → Nat.card ω.isometryGroup = 979200)
    {T : Type} [Group T] [Nontrivial T] (τ : ω.isometryGroup ≃* T) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce T n := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Finite V := Module.finite_of_finite K
  have : Finite ω.isometryGroup := Finite.of_injective
    (fun g : ω.isometryGroup => (g.1 : V → V)) fun g h hgh =>
      Subtype.ext (LinearEquiv.ext (congrFun hgh))
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f, hq⟩ : ∃ f : ℕ, Nat.card K = 2 ^ f := by
    have := Fintype.ofFinite K
    obtain ⟨m, -, hm⟩ := FiniteField.card K 2
    exact ⟨m, by rw [Nat.card_eq_fintype_card, hm]⟩
  have hf : 2 ≤ f := (Nat.pow_le_pow_iff_right one_lt_two).1 (hq ▸ hK : 2 ^ 2 ≤ 2 ^ f)
  have hK2 : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    have := Fintype.ofFinite K
    classical
    obtain ⟨t, -, h4⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {0, 1})
      (t := (Finset.univ : Finset K)) (lt_of_le_of_lt Finset.card_le_two (by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega))
    exact ⟨t, fun h => h4 (by simp [h]), fun h => h4 (by simp [h])⟩
  have hind : ∀ {G : Type} [Group G] [Finite G] (π : ω.isometryGroup →* G),
      (∀ g ∈ π.ker, g ∈ τ.toMonoidHom.ker) → π.range.Normal →
      Subgroup.centralizer (π.range : Set G) = ⊥ → ∀ r : ℕ, r.Prime → ¬ r ∣ 2 →
      (∀ i, 0 < i → i < f * Module.finrank K V → ¬ r ∣ 2 ^ i - 1) → ¬ r ∣ π.range.index :=
    fun {G} _ _ π hπ _ hcent r hr hr2 hri =>
      hω.not_dvd_index_range_of_two hnd h2 hK2 (by omega) hq π
        ((injective_iff_map_eq_one π).2 fun g hg => (map_eq_one_iff _ τ.injective).1 (hπ g hg))
        hcent hr hr2 hri
  by_cases hc : Module.finrank K V = 4 ∧ Nat.card K = 4
  · -- dimension 4, the field with 4 elements
    obtain rfl : f = 2 := Nat.pow_right_injective le_rfl (hq.symm.trans hc.2)
    rw [hc.1] at hind
    refine simplePrimeOnce_of_forall_mulAction τ.toMonoidHom τ.surjective
      fun {G} _ _ π {X} _ _ _ _ hker hN hcent hcard hnn hfac hsq _ => ?_
    have hcardΓ : Nat.card ω.isometryGroup = 979200 := hΓ hc.1 hc.2
    have hcardS : Nat.card π.range = 979200 := by
      rw [← hcardΓ]
      exact (Nat.card_congr (MonoidHom.ofInjective ((injective_iff_map_eq_one π).2 fun g hg =>
        (map_eq_one_iff _ τ.injective).1 (hker g hg))).toEquiv).symm
    have hcardG : Nat.card G = 979200 * π.range.index := by
      rw [← hcardS, π.range.card_mul_index]
    have hnS : n ∣ 979200 := by
      obtain ⟨x⟩ := ‹Nonempty X›
      rw [← hcardΓ, ← hcard, ← MulAction.index_stabilizer_of_transitive (G := ω.isometryGroup) x]
      exact Subgroup.index_dvd_card _
    have h17 : 17 ≤ n := (Nat.Prime.dvd_factorial (by norm_num)).1
      ((hcardG ▸ (by norm_num : 17 ∣ 979200).mul_right _ : 17 ∣ Nat.card G).trans hfac)
    refine (false_of_dvd_card_psp_four_four (i := π.range.index) hn h17 hnS (hcardG ▸ hnn)
      (fun r hr => ?_) fun h3 => hcardG ▸ hsq 17 (by norm_num) h3).elim
    have h3 := hind π hker hN hcent r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact h3 (by norm_num) (by norm_num) fun i h1 h2 => by interval_cases i <;> norm_num
  -- the other cases
  have hfN : 8 ≤ f * Module.finrank K V := Nat.mul_le_mul hf hdim
  obtain ⟨r, hr, hr2, -, hr1, hri⟩ := exists_prime_dvd_pow_sub_one Nat.prime_two
    (m := f * Module.finrank K V) (.inr (by omega)) (by omega)
  refine simplePrimeOnce_of_stabilizer_eq_top τ.toMonoidHom τ.surjective hn hr hr2
    ?_ (fun π hπ hN hcent => hind π hπ hN hcent r hr hr2 hri)
    fun {X} _ _ _ hcard hrH => ?_
  · refine Dvd.dvd.trans ?_ (dvd_card_isometryGroup hω hnd)
    rwa [Module.natCard_eq_pow_finrank (K := K), hq, ← pow_mul]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- the stabiliser of a point has the commutators of a subgroup of index 1 or 2 of a 2-group
  have key : ∀ E : Submodule K V, (∀ e ∈ E, ω v e = 0) → ∃ x : X,
      ∃ M : Subgroup ω.isometryGroup,
        (∀ g ∈ flagGroup ω v E, ∀ k ∈ flagGroup ω v E, g ∉ M → k ∉ M → g⁻¹ * k ∈ M) ∧
        ∀ g ∈ M, ∀ k ∈ M, g⁻¹ * k⁻¹ * g * k ∈ MulAction.stabilizer ω.isometryGroup x := by
    intro E hE
    have hP := isPGroup_flagGroup 2 hnd hE
    obtain ⟨x, j, hj3, hj⟩ := hP.exists_index_stabilizer (X := X) (m := 3)
      (hcard ▸ (by norm_num : 2 ^ 3 = 8) ▸ hn.1)
    obtain ⟨M, hM2, hML⟩ := hP.exists_commutator_mem hj (by omega)
    refine ⟨x, M.map (flagGroup ω v E).subtype, fun g hg k hk hgM hkM => ?_, ?_⟩
    · exact ⟨_, hM2 ⟨g, hg⟩ ⟨k, hk⟩ (fun h1 => hgM ⟨_, h1, rfl⟩) fun h1 => hkM ⟨_, h1, rfl⟩, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩
      exact hML g hg k hk
  suffices h : ∃ x : X, ∀ s, hω.symplecticTransvection v s ∈
      MulAction.stabilizer ω.isometryGroup x by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hω.eq_top_of_forall_symplecticTransvection_mem hnd hK2 hq hr hr2 hri (hrH x) hv hx⟩
  obtain h4 | h5 : Module.finrank K V = 4 ∨ 5 ≤ Module.finrank K V := by omega
  · -- dimension 4, at least 8 elements
    have hK4 : 4 < Nat.card K := lt_of_le_of_ne hK fun h => hc ⟨h4, h.symm⟩
    obtain ⟨w, u, hw, hu, hwu⟩ := exists_orthogonal_pair hnd hv (by omega)
    have hu' : ω v ((ω w u)⁻¹ • u) = 0 := by rw [map_smul, hu, smul_zero]
    have hwu' : ω w ((ω w u)⁻¹ • u) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hwu]
    set u₁ := (ω w u)⁻¹ • u
    obtain ⟨x, M, hM, hL⟩ := key (Submodule.span K {u₁}) fun e he => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 he
      rw [map_smul, hu', smul_zero]
    refine ⟨x, hω.symplecticTransvection_mem_of_commutator_mem h2 hK4 hu' hw hwu'
      (fun s => fixingGroup_le_flagGroup v _ (hω.symplecticTransvection_mem_fixingGroup
        (Submodule.mem_span_singleton_self _) (fun e he => ?_) s))
      (fun c => siegelGroup_le_flagGroup v _ (hω.flagMap_mem hw c)) hM hL⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 he
    rw [map_smul, hω.self_eq_zero, smul_zero]
  · -- dimension at least 5
    obtain ⟨u, u', d, d', hu, hu', hd, hd', huu, hdu, hdu', hd'u'⟩ :=
      hω.exists_orthogonal_plane hnd hv h5
    obtain ⟨x, M, hM, hL⟩ := key (Submodule.span K {u, u'}) fun e he => by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 he
      rw [map_add, map_smul, map_smul, hu, hu', smul_zero, smul_zero, add_zero]
    refine ⟨x, hω.symplecticTransvection_mem_of_commutator_mem_of_plane h2 hK2 hu hu' hd hd' huu hdu
      hdu' hd'u' (fun a b s => fixingGroup_le_flagGroup v _
        (hω.symplecticTransvection_mem_fixingGroup (Submodule.mem_span_pair.2 ⟨a, b, rfl⟩)
          (fun e he => ?_) s))
      (fun w hw c => siegelGroup_le_flagGroup v _ (hω.flagMap_mem hw c)) hM hL⟩
    obtain ⟨a', b', rfl⟩ := Submodule.mem_span_pair.1 he
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hω.self_eq_zero, huu,
      hω.apply_eq_zero_symm huu, smul_eq_mul, mul_zero, add_zero]

/-- **The statement for the isometry group of an alternating form** over the field with 2 elements,
in dimension at least 5. -/
theorem simplePrimeOnce_of_isometryGroup_of_card_eq_two (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hK : Nat.card K = 2) (hdim : 5 ≤ Module.finrank K V)
    (hperf : commutator ω.isometryGroup = ⊤)
    (hΓ : Module.finrank K V = 6 → Nat.card ω.isometryGroup = 1451520)
    {T : Type} [Group T] [Nontrivial T] (τ : ω.isometryGroup ≃* T) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce T n := by
  have h2 := two_eq_zero_of_card_eq_two hK
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Finite V := Module.finite_of_finite K
  have : Finite ω.isometryGroup := Finite.of_injective
    (fun g : ω.isometryGroup => (g.1 : V → V)) fun g h hgh =>
      Subtype.ext (LinearEquiv.ext (congrFun hgh))
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine simplePrimeOnce_of_forall_mulAction τ.toMonoidHom τ.surjective
    fun {G} _ _ π {X} _ _ _ _ hker hN hcent hcard hnn hfac hsq hφ => ?_
  have hπ : Function.Injective π := (injective_iff_map_eq_one π).2 fun g hg =>
    (map_eq_one_iff _ τ.injective).1 (hker g hg)
  have hrange := hω.range_eq_top_of_card_eq_two hnd hK hdim π hπ hcent
  have hcardG : Nat.card G = Nat.card ω.isometryGroup :=
    (Nat.card_congr (Equiv.ofBijective π ⟨hπ, MonoidHom.range_eq_top.1 hrange⟩)).symm
  -- `n` is odd, for `G` has no homomorphism onto a group with 2 elements
  have hodd : ¬ 2 ∣ n := fun h => by
    obtain ⟨φ, h1⟩ := hφ (even_iff_two_dvd.2 h)
    refine h1 (MonoidHom.ext fun y => ?_)
    obtain ⟨g, rfl⟩ := MonoidHom.range_eq_top.1 hrange y
    exact Group.Abelianization.commutator_le_ker (φ.comp π) (hperf ▸ Subgroup.mem_top g)
  -- a point fixed by a Sylow subgroup
  let U : Sylow 2 ω.isometryGroup := default
  obtain ⟨v, hv, hUv⟩ := exists_forall_apply_eq 2 U.isPGroup
  obtain ⟨x, j, hj1, hj⟩ := U.isPGroup.exists_index_stabilizer (X := X) (m := 1)
    (by rwa [pow_one, hcard])
  obtain rfl : j = 0 := by omega
  have hUx : siegelGroup ω v ≤ MulAction.stabilizer ω.isometryGroup x := fun g hg => by
    have h3 : MulAction.stabilizer U x = ⊤ := Subgroup.index_eq_one.1 (by rw [hj, pow_zero])
    exact (h3 ▸ Subgroup.mem_top _ :
      (⟨g, siegelGroup_le_sylow U hUv hg⟩ : U) ∈ MulAction.stabilizer U x)
  refine ⟨x, ?_⟩
  by_cases h6 : Module.finrank K V = 6
  · -- dimension 6: the orders
    rw [hcardG, hΓ h6] at hnn hfac hsq
    have h3 : n ∣ 3 := by
      have h7 : ¬ 7 ∣ n := fun h => absurd (hsq 7 (by norm_num) h) (by norm_num)
      have h5 : ¬ 5 ∣ n := fun h => absurd (hsq 5 (by norm_num) h) (by norm_num)
      have h9 : ¬ 3 * 3 ∣ n := hn.2 3 Nat.prime_three (by norm_num)
      have h1 : n ∣ 3 ^ 4 := by
        have h8 : n ∣ 3 ^ 4 * (2 ^ 9 * 5 * 7) := (Dvd.intro _ rfl).trans (hnn.trans (by norm_num))
        refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
          (Nat.Coprime.pow_right _ ?_) ?_) ?_) h8
        · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
        · exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5).symm
        · exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7).symm
      obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h1
      refine (pow_dvd_pow 3 ?_ : 3 ^ i ∣ 3 ^ 1)
      by_contra! h
      exact h9 (pow_dvd_pow 3 h : 3 ^ 2 ∣ 3 ^ i)
    have h4 : (1451520 : ℕ) ∣ Nat.factorial 3 := hfac.trans (Nat.factorial_dvd_factorial
      (Nat.le_of_dvd (by norm_num) h3))
    exact absurd h4 (by decide)
  · -- the other dimensions
    obtain ⟨r, hr, hr2, -, hr1, hri⟩ := exists_prime_dvd_pow_sub_one Nat.prime_two
      (m := Module.finrank K V) (.inr h6) (by omega)
    have hrΓ : r ∣ Nat.card ω.isometryGroup := by
      refine Dvd.dvd.trans ?_ (dvd_card_isometryGroup hω hnd)
      rwa [Module.natCard_eq_pow_finrank (K := K), hK]
    have hrx := dvd_card_stabilizer_of_not_dvd_index hn hr hr2 hrΓ π hcard hsq
      (by rw [hrange, Subgroup.index_top]; exact hr.not_dvd_one) x
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨⟨A, hA⟩, hAr⟩ := exists_prime_orderOf_dvd_card' r hrx
    rw [Subgroup.orderOf_mk] at hAr
    refine hω.eq_top_of_siegelGroup_le hnd hv hUx hA
      (LinearEquiv.eq_bot_or_eq_top_of_pow_eq_one (p := 2) (f := 1) (by rw [hK, pow_one]) hr hr2
        (by rwa [one_mul]) (congrArg Subtype.val (hAr ▸ pow_orderOf_eq_one A)) fun h => ?_)
    rw [show A = 1 from Subtype.ext h, orderOf_one] at hAr
    exact hr.one_lt.ne hAr

open TauCeti in
/-- **The statement on `PSp(2 m, q)`**, `m ≥ 2`, `q` a power of 2, `(m, q) ≠ (2, 2)`, with no
hypothesis. -/
theorem simplePrimeOnce_psp_two {m : ℕ} (hm : 2 ≤ m) {F : Type} [Field F] [Finite F]
    (h2 : (2 : F) = 0) (hF : 3 ≤ m ∨ 4 ≤ Nat.card F) {n : ℕ} (hn : AlmostSquarefree n)
    [Nontrivial (GLSymplecticFin m F ⧸ Subgroup.center (GLSymplecticFin m F))] :
    SimplePrimeOnce (GLSymplecticFin m F ⧸ Subgroup.center (GLSymplecticFin m F)) n := by
  let ω : LinearMap.BilinForm F (Fin (m + m) → F) := Matrix.toBilin' (JFin m F)
  have he : ∀ x y, ω x y = LinearEquiv.refl F (Fin (m + m) → F) x ⬝ᵥ
      (JFin m F).mulVec (LinearEquiv.refl F (Fin (m + m) → F) y) := fun x y =>
    Matrix.toBilin'_apply' _ _ _
  have hω : ω.IsAlt := fun x => (he x x).trans (dotProduct_JFin_mulVec_self x)
  have hnd : ω.Nondegenerate := (nondegenerate_JFin (m := m) (R := F)).toBilin'
  let E := LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin he
  have hchar : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- the centre is trivial
  have hbot : Subgroup.center (GLSymplecticFin m F) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
    obtain ⟨c, hc, hc2⟩ := (GLSymplecticFin.mem_center_iff _).1 hg
    have hc1 : c = 1 := by
      have h3 : (c - 1) ^ 2 = 0 := by linear_combination hc2 + (1 - c) * h2
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
    refine Subtype.ext (Units.ext ?_)
    rw [hc, hc1, map_one]
    rfl
  have hN : Module.finrank F (Fin (m + m) → F) = m + m := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let τ := E.trans (QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.quotientMulEquivOfEq hbot.symm))
  have hcard : Nat.card ω.isometryGroup =
      Nat.card F ^ m ^ 2 * ∏ i ∈ Finset.range m, (Nat.card F ^ (2 * (i + 1)) - 1) := by
    rw [Nat.card_congr (E.trans ((GLSymplecticFin.mulEquivGLSymplectic m F).trans
      (GLSymplectic.mulEquivSymplecticGroup (Fin m) F))).toEquiv, Matrix.card_symplecticGroup_field,
      Fintype.card_fin]
  by_cases hF4 : 4 ≤ Nat.card F
  · refine simplePrimeOnce_of_isometryGroup_two hω hnd h2 (by omega) hF4 (fun h4 hF4 => ?_) τ hn
    obtain rfl : m = 2 := by omega
    rw [hcard, hF4]
    simp [Finset.prod_range_succ]
  have hm3 : 3 ≤ m := hF.resolve_right hF4
  have hF2 : Nat.card F = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := Fintype.ofFinite F
    obtain ⟨k, -, hk⟩ := FiniteField.card F 2
    rw [← Nat.card_eq_fintype_card] at hk
    obtain h1 | h1 : (k : ℕ) = 1 ∨ 2 ≤ (k : ℕ) := by have := k.pos; omega
    · rw [hk, h1, pow_one]
    · exact absurd (hk ▸ (Nat.pow_le_pow_right two_pos h1 : 2 ^ 2 ≤ 2 ^ (k : ℕ))) hF4
  refine simplePrimeOnce_of_isometryGroup_of_card_eq_two hω hnd hF2 (by omega) ?_ (fun h6 => ?_) τ
    hn
  · have h3 := map_commutator_eq (E.symm : GLSymplecticFin m F →* ω.isometryGroup)
    rw [GLSymplecticFin.commutator_eq_top_of_three_le hm3, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 E.symm.surjective] at h3
    exact h3.symm
  · obtain rfl : m = 3 := by omega
    rw [hcard, hF2]
    simp [Finset.prod_range_succ]

/-- **The statement on the simple groups `B_2(q)` of the classification**, with no hypothesis. -/
theorem simplePrimeOnce_lie_B_two_all {n : ℕ} (hn : AlmostSquarefree n) {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.B 2 q).Valid) :
    SimplePrimeOnce (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  by_cases hq : q.p = 2
  swap
  · exact simplePrimeOnce_lie_B_two hn hq hv
  let d := TauCeti.TypeB2LieIndex.of q hv
  have hs := d.isSimpleGroup_group
  have := d.projectiveSymplecticEquivGroup.toEquiv.nontrivial
  have h := simplePrimeOnce_psp_two le_rfl
    (F := GaloisField d.val.val.characteristic d.val.val.fieldExponent) ?_ ?_ hn
  · unfold TauCeti.ValidLieTypeIndex.Group
    rw [TauCeti.ValidLieTypeIndex.steinberg_B, TauCeti.GraphTwistedIndex.steinberg_B]
    exact h.congr d.projectiveSymplecticEquivGroup
  · have h3 : d.val.val.characteristic = 2 :=
      (TauCeti.LieTypeIndex.characteristic_B 2 q).trans hq
    exact_mod_cast (CharP.cast_eq_zero_iff
      (GaloisField d.val.val.characteristic d.val.val.fieldExponent)
      d.val.val.characteristic 2).2 h3.dvd
  · rw [GaloisField.card _ _ d.val.val.fieldExponent_pos.ne',
      ← TauCeti.ValidLieTypeIndex.fieldOrder_eq_characteristic_pow]
    exact .inr d.four_le_fieldOrder

/-- **The whole conjecture from the classification of finite simple groups, the orders of the
sporadic groups, the bound of A. Maróti and the statement on the simple groups of Lie type** other
than `A_r(q) = PSL(r + 1, q)`, `C_r(q) = PSp(2 r, q)`, `B_2(q) = PSp(4, q)`, and
`²A_r(q) = PSU(r + 1, q)`. -/
theorem bciNoteClockConjecture_of_lie_ne_ABC (hC : TauCeti.ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : TwoTransitiveOrderBound)
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : TauCeti.ValidLieTypeIndex,
      (∀ r q, i.1 ≠ .A r q) → (∀ r q, i.1 ≠ .C r q) → (∀ q, i.1 ≠ .B 2 q) →
        (∀ r q, i.1 ≠ .twistedA r q) → SimplePrimeOnce i.Group n) :
    BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie_ne_AC_twistedA hC hO hB fun n hn hp h4 i hA hC' _ hA' => by
    obtain ⟨i, hv⟩ := i
    by_cases h : ∃ q, i = .B 2 q
    · obtain ⟨q, rfl⟩ := h
      exact simplePrimeOnce_lie_B_two_all hn hv
    · exact hL n hn hp h4 ⟨i, hv⟩ hA hC' (fun q hq => h ⟨q, hq⟩) hA'

/-- **A known theorem, used as a hypothesis**: the group `B_r(q)` of the classification, for `r ≥ 3`
and `q` a power of 2, is the projective symplectic group `PSp(2 r, q)`. -/
def TypeBEvenSymplectic : Prop :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ∀ (r : ℕ) (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.B r q).Valid), 3 ≤ r → q.p = 2 →
    Nonempty (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩ ≃*
      TauCeti.GLSymplecticFin r (GaloisField 2 q.exponent) ⧸
        Subgroup.center (TauCeti.GLSymplecticFin r (GaloisField 2 q.exponent)))

/-- **The statement on the simple groups `B_r(q)` of the classification**, `r ≥ 3` and `q` even,
from their identification with the symplectic groups. -/
theorem simplePrimeOnce_lie_B_even (hB : TypeBEvenSymplectic) {n : ℕ} (hn : AlmostSquarefree n)
    {r : ℕ} {q : TauCeti.PrimePower} (hv : (TauCeti.LieTypeIndex.B r q).Valid) (hr : 3 ≤ r)
    (hq : q.p = 2) : SimplePrimeOnce (TauCeti.ValidLieTypeIndex.Group ⟨_, hv⟩) n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := hB r q hv hr hq
  have : NeZero r := ⟨by omega⟩
  have := TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center
    (TauCeti.GLSymplecticFin.commutator_eq_top_of_three_le (K := GaloisField 2 q.exponent) hr)
  exact (simplePrimeOnce_psp_two (by omega) (CharTwo.two_eq_zero) (.inl hr) hn).congr e.symm

/-- **The whole conjecture from the classification of finite simple groups, the orders of the
sporadic groups, the bound of A. Maróti, the identification of `B_r(q)`, `q` even, with
`PSp(2 r, q)` and the statement on the simple groups of Lie type** other than `A_r(q)`, `C_r(q)`,
`²A_r(q)`, `B_2(q)` and `B_r(q)` with `q` even. -/
theorem bciNoteClockConjecture_of_typeBEvenSymplectic (hC : TauCeti.ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : TwoTransitiveOrderBound) (hBC : TypeBEvenSymplectic)
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : TauCeti.ValidLieTypeIndex,
      (∀ r q, i.1 ≠ .A r q) → (∀ r q, i.1 ≠ .C r q) → (∀ r q, i.1 = .B r q → 3 ≤ r ∧ q.p ≠ 2) →
        (∀ r q, i.1 ≠ .twistedA r q) → SimplePrimeOnce i.Group n) :
    BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie_ne_ABC hC hO hB fun n hn hp h4 i hA hC' hB2 hA' => by
    obtain ⟨i, hv⟩ := i
    by_cases h : ∃ r q, i = .B r q ∧ q.p = 2
    · obtain ⟨r, q, rfl, hq⟩ := h
      have h1 := (TauCeti.LieTypeIndex.inStandardRange_iff _).1
        ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
      have h2 : 2 ≤ r := h1.1
      have h3 : r ≠ 2 := fun h => hB2 q (congrArg (TauCeti.LieTypeIndex.B · q) h)
      exact simplePrimeOnce_lie_B_even hBC hn hv (by omega) hq
    · refine hL n hn hp h4 ⟨i, hv⟩ hA hC' (fun r q hi => ⟨?_, fun hq => h ⟨r, q, hi, hq⟩⟩) hA'
      obtain rfl : i = .B r q := hi
      have h1 := (TauCeti.LieTypeIndex.inStandardRange_iff _).1
        ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
      have h2 : 2 ≤ r := h1.1
      have h3 : r ≠ 2 := fun h => hB2 q (congrArg (TauCeti.LieTypeIndex.B · q) h)
      omega

end OrbitCover.Squarefree
