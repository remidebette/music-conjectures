module

public import MusicConjectures.Chords.BCISymplecticEvenGroup
public import MusicConjectures.Chords.BCIUnitaryLie
public import TauCeti.LinearAlgebra.SymplecticGroup.Card

/-!
# The statement on one simple group: `PSp(2 m, q)`, `q ≥ 4` even

The statement `SimplePrimeOnce T n` is proved for `T = PSp(2 m, q)`, `m ≥ 2`, `q ≥ 4` a power of 2,
with no hypothesis (`simplePrimeOnce_psp_two`). With the case of `q` odd (`BCISymplectic.lean`) this
is the statement for all the groups `B_2(q)` of the classification (`simplePrimeOnce_lie_B_two_all`).

*Proof for `(m, q) ≠ (2, 4)`.* The plan is that of `BCISymplectic.lean`, with `r` a prime for which
2 has order `2 m f`, `q = 2 ^ f`, and with two changes, both in `BCISymplecticEvenGroup.lean`.

* `r` does not divide the index of `T` in `G`: this is shown with a Sylow 2-subgroup, for the groups
  of transvections need not be permuted by `G`.
* As 8 does not divide `n`, a 2-subgroup has an orbit of at most 4 points. So the stabiliser of a
  point has the commutators of a subgroup of index 1 or 2 of `flagGroup`, and among them are all the
  transvections with some centre.

*Proof for `PSp(4, 4)`.* The order of `T` is `979200 = 2 ^ 8 * 3 ^ 2 * 5 ^ 2 * 17`, and none of the
primes 17, 19, 29, 59 divides the index of `T` in `G`. So 17 does not divide `n`, and `n` divides 60.
As 17 divides the order of `G`, `n` is at least 17: it is 20, 30 or 60. But `n - 1` divides the order
of `G`, which is 2-transitive, and it is 19, 29 or 59.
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
      fun {G} _ _ π {X} _ _ _ _ hker hN hcent hcard hnn hfac hsq => ?_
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

open TauCeti in
/-- **The statement on `PSp(2 m, q)`**, `m ≥ 2`, `q ≥ 4` a power of 2, with no hypothesis. -/
theorem simplePrimeOnce_psp_two {m : ℕ} (hm : 2 ≤ m) {F : Type} [Field F] [Finite F] (h2 : (2 : F) = 0)
    (hF : 4 ≤ Nat.card F) {n : ℕ} (hn : AlmostSquarefree n)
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
  refine simplePrimeOnce_of_isometryGroup_two hω hnd h2 (by omega) hF (fun h4 hF4 => ?_)
    (E.trans (QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hbot.symm)))
    hn
  obtain rfl : m = 2 := by omega
  rw [Nat.card_congr (E.trans ((GLSymplecticFin.mulEquivGLSymplectic 2 F).trans
    (GLSymplectic.mulEquivSymplecticGroup (Fin 2) F))).toEquiv, Matrix.card_symplecticGroup_field,
    hF4, Fintype.card_fin, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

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
    exact d.four_le_fieldOrder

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

end OrbitCover.Squarefree
