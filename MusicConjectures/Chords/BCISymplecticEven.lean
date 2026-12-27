module

public import MusicConjectures.Chords.BCISymplecticEvenGroup
public import MusicConjectures.Chords.BCIUnitaryLie
public import TauCeti.LinearAlgebra.SymplecticGroup.Card

/-!
# The statement on one simple group: `PSp(4, q)`, `q` even

The statement `SimplePrimeOnce T n` is proved for `T = PSp(4, q)`, `q ≥ 4` a power of 2, with no
hypothesis (`simplePrimeOnce_psp_four_two`). With the case of `q` odd (`BCISymplectic.lean`) this is
the statement for all the groups `B_2(q)` of the classification (`simplePrimeOnce_lie_B_two_all`).

*Proof for `q ≥ 8`.* The plan is that of `BCISymplectic.lean`, with `r` a prime for which 2 has order
`4 f`, `q = 2 ^ f`, and with two changes, both in `BCISymplecticEvenGroup.lean`.

* `r` does not divide the index of `T` in `G`: this is shown with a Sylow 2-subgroup, for the groups
  of transvections need not be permuted by `G`.
* As 8 does not divide `n`, a 2-subgroup has an orbit of at most 4 points. So the stabiliser of a
  point has the commutators of a subgroup of index 1 or 2 of `flagGroup`, and among them are all the
  transvections with some centre.

*Proof for `q = 4`.* The order of `T` is `979200 = 2 ^ 8 * 3 ^ 2 * 5 ^ 2 * 17`, and none of the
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
dimension 4, for a field with at least 4 elements. -/
theorem simplePrimeOnce_of_isometryGroup_two (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (h2 : (2 : K) = 0) (hdim : Module.finrank K V = 4) {f : ℕ} (hq : Nat.card K = 2 ^ f)
    (hf : 2 ≤ f)
    (hΓ : Nat.card ω.isometryGroup = 2 ^ (f * 4) * ((2 ^ (f * 2) - 1) * (2 ^ (f * 4) - 1)))
    {T : Type} [Group T] [Nontrivial T] (τ : ω.isometryGroup ≃* T) {n : ℕ}
    (hn : AlmostSquarefree n) : SimplePrimeOnce T n := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have : Finite V := Module.finite_of_finite K
  have : Finite ω.isometryGroup := Finite.of_injective
    (fun g : ω.isometryGroup => (g.1 : V → V)) fun g h hgh =>
      Subtype.ext (LinearEquiv.ext (congrFun hgh))
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : ¬ 2 ∣ (2 ^ (f * 2) - 1) * (2 ^ (f * 4) - 1) := by
    have h3 : ∀ m, 0 < m → ¬ 2 ∣ 2 ^ m - 1 := fun m hm h => by
      have h4 := dvd_pow_self 2 hm.ne'
      have := Nat.one_le_two_pow (n := m)
      omega
    rw [Nat.prime_two.dvd_mul]
    exact not_or.2 ⟨h3 _ (by omega), h3 _ (by omega)⟩
  have hind : ∀ {G : Type} [Group G] [Finite G] (π : ω.isometryGroup →* G),
      (∀ g ∈ π.ker, g ∈ τ.toMonoidHom.ker) → π.range.Normal →
      Subgroup.centralizer (π.range : Set G) = ⊥ → ∀ r : ℕ, r.Prime → ¬ r ∣ 2 →
      (∀ i, 0 < i → i < f * 4 → ¬ r ∣ 2 ^ i - 1) → ¬ r ∣ π.range.index :=
    fun {G} _ _ π hπ _ hcent r hr hr2 hri =>
      hω.not_dvd_index_range_of_two hnd h2 hdim hq hf hodd hΓ π
        ((injective_iff_map_eq_one π).2 fun g hg => (map_eq_one_iff _ τ.injective).1 (hπ g hg))
        hcent hr hr2 hri
  obtain rfl | hf3 : f = 2 ∨ 3 ≤ f := by omega
  · -- the field with 4 elements
    intro X _ _ G S hG ⟨c, hc, h⟩ hS hcent ⟨e⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · exact .inl fun g _ => Subsingleton.elim 1 g ▸ one_mem G
    by_contra! hcon
    obtain ⟨-, hsq⟩ := hcon
    let π : ω.isometryGroup →* G := S.subtype.comp (e.symm.toMonoidHom.comp τ.toMonoidHom)
    have hπr : π.range = S := by
      ext x
      constructor
      · rintro ⟨g, rfl⟩
        exact (e.symm (τ g)).2
      · intro hx
        exact ⟨τ.symm (e ⟨x, hx⟩), by
          change (e.symm (τ (τ.symm (e ⟨x, hx⟩)))).1 = x
          rw [τ.apply_symm_apply, e.symm_apply_apply]⟩
    have hcardS : Nat.card S = 979200 := by
      rw [Nat.card_congr (e.trans τ.symm).toEquiv, hΓ]; norm_num
    have hcardG : Nat.card G = 979200 * S.index := by rw [← hcardS, S.card_mul_index]
    have hSbot : S ≠ ⊥ := fun h0 => by
      rw [h0, Subgroup.card_bot] at hcardS
      omega
    have hSX : MulAction.IsPretransitive S X := by
      have : MulAction.IsPreprimitive G X := MulAction.isPreprimitive_of_is_two_pretransitive hG
      exact MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot S hSbot
    have hnS : n ∣ 979200 := by
      obtain ⟨x⟩ := id hX
      rw [← hcardS, ← h.card_eq, ← MulAction.index_stabilizer_of_transitive (G := S) x]
      exact Subgroup.index_dvd_card _
    have h17 : 17 ≤ n := by
      have h3 := (hcardG ▸ (by norm_num : 17 ∣ 979200).mul_right _ : 17 ∣ Nat.card G).trans
        G.card_subgroup_dvd_card
      rw [Nat.card_perm, h.card_eq] at h3
      exact (Nat.Prime.dvd_factorial (by norm_num)).1 h3
    refine false_of_dvd_card_psp_four_four (i := S.index) hn h17 hnS ?_ (fun r hr => ?_)
      fun h3 => hcardG ▸ hsq 17 (by norm_num) h3
    · have : Nontrivial X := by
        rw [← Finite.one_lt_card_iff_nontrivial, h.card_eq]; omega
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      have h1 := MulAction.IsMultiplyPretransitive.index_of_fixingSubgroup_eq (G := G) {x, y}
        (by rwa [Set.ncard_pair hxy])
      rw [Set.ncard_pair hxy, h.card_eq, Nat.choose_two_right, Nat.factorial_two,
        Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd] at h1
      exact hcardG ▸ h1 ▸ Subgroup.index_dvd_card _
    · have h3 := hind π (fun g hg => (map_eq_one_iff _ e.symm.injective).1 (Subtype.ext hg))
        (hπr ▸ hS) (by rw [hπr]; exact hcent) r
      rw [hπr] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact h3 (by norm_num) (by norm_num) fun i h1 h2 => by interval_cases i <;> norm_num
  -- at least 8 elements
  obtain ⟨r, hr, hr2, -, hr1, hri⟩ := exists_prime_dvd_pow_sub_one (m := f * 4) Nat.prime_two
    (.inr (by omega)) (by omega)
  refine simplePrimeOnce_of_stabilizer_eq_top τ.toMonoidHom τ.surjective hn hr hr2
    (hr1.trans ?_) (fun π hπ hN hcent => hind π hπ hN hcent r hr hr2 hri)
    fun {X} _ _ _ hcard hrH => ?_
  · rw [hΓ]; exact (Dvd.intro_left _ rfl).mul_left _
  have hK : 4 < Nat.card K := by
    rw [hq]
    exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hf3)
  have hK2 : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    obtain ⟨a, -, b, -, ha, hb, hab⟩ := Set.exists_ne_zero_ne_of_sub_mem hK Set.univ
      fun c hc => absurd (Set.mem_univ c) hc
    by_cases h : a = 1
    · exact ⟨b, hb, fun h1 => hab (h.trans h1.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, u, hw, hu, hwu⟩ := exists_orthogonal_pair hnd hv (by omega)
  have hu' : ω v ((ω w u)⁻¹ • u) = 0 := by rw [map_smul, hu, smul_zero]
  have hwu' : ω w ((ω w u)⁻¹ • u) = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hwu]
  -- the stabiliser of a point has the commutators of a subgroup of index 1 or 2
  have hP := hω.isPGroup_flagGroup 2 hu'
  set P := hω.flagGroup v ((ω w u)⁻¹ • u) with hPdef
  obtain ⟨x, j, hj3, hj⟩ := hP.exists_index_stabilizer (X := X) (m := 3)
    (hcard ▸ (by norm_num : 2 ^ 3 = 8) ▸ hn.1)
  obtain ⟨M, hM2, hML⟩ := hP.exists_commutator_mem hj (by omega)
  refine ⟨x, hω.eq_top_of_forall_symplecticTransvection_mem hnd hK2 hq hr hr2 (hdim.symm ▸ hri)
    (hrH x) hv fun s => ?_⟩
  refine hω.symplecticTransvection_mem_of_commutator_mem h2 hK hu' hw hwu' (P := P)
    (M := M.map P.subtype) (hω.symplecticTransvection_mem_flagGroup v _)
    (fun c => hω.siegelGroup_le_flagGroup v _ (hω.flagMap_mem hw c)) ?_ ?_ s
  · intro g hg k hk hgM hkM
    exact ⟨_, hM2 ⟨g, hg⟩ ⟨k, hk⟩ (fun h1 => hgM ⟨_, h1, rfl⟩) fun h1 => hkM ⟨_, h1, rfl⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩
    exact hML g hg k hk

open TauCeti in
/-- **The statement on `PSp(4, q)`**, `q ≥ 4` a power of 2, with no hypothesis. -/
theorem simplePrimeOnce_psp_four_two {F : Type} [Field F] [Finite F] (h2 : (2 : F) = 0)
    (hF : 4 ≤ Nat.card F) {n : ℕ} (hn : AlmostSquarefree n)
    [Nontrivial (GLSymplecticFin 2 F ⧸ Subgroup.center (GLSymplecticFin 2 F))] :
    SimplePrimeOnce (GLSymplecticFin 2 F ⧸ Subgroup.center (GLSymplecticFin 2 F)) n := by
  let ω : LinearMap.BilinForm F (Fin (2 + 2) → F) := Matrix.toBilin' (JFin 2 F)
  have he : ∀ x y, ω x y = LinearEquiv.refl F (Fin (2 + 2) → F) x ⬝ᵥ
      (JFin 2 F).mulVec (LinearEquiv.refl F (Fin (2 + 2) → F) y) := fun x y =>
    Matrix.toBilin'_apply' _ _ _
  have hω : ω.IsAlt := fun x => (he x x).trans (dotProduct_JFin_mulVec_self x)
  have hnd : ω.Nondegenerate := (nondegenerate_JFin (m := 2) (R := F)).toBilin'
  let E := LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin he
  have hchar : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f, hq⟩ : ∃ f : ℕ, Nat.card F = 2 ^ f := by
    have := Fintype.ofFinite F
    obtain ⟨m, -, hm⟩ := FiniteField.card F 2
    exact ⟨m, by rw [Nat.card_eq_fintype_card, hm]⟩
  have hf : 2 ≤ f := (Nat.pow_le_pow_iff_right one_lt_two).1 (hq ▸ hF : 2 ^ 2 ≤ 2 ^ f)
  -- the centre is trivial
  have hbot : Subgroup.center (GLSymplecticFin 2 F) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
    obtain ⟨c, hc, hc2⟩ := (GLSymplecticFin.mem_center_iff _).1 hg
    have hc1 : c = 1 := by
      have h3 : (c - 1) ^ 2 = 0 := by linear_combination hc2 + (1 - c) * h2
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
    refine Subtype.ext (Units.ext ?_)
    rw [hc, hc1, map_one]
    rfl
  refine simplePrimeOnce_of_isometryGroup_two hω hnd h2
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]) hq hf ?_
    (E.trans (QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hbot.symm)))
    hn
  rw [Nat.card_congr (E.trans ((GLSymplecticFin.mulEquivGLSymplectic 2 F).trans
    (GLSymplectic.mulEquivSymplecticGroup (Fin 2) F))).toEquiv, Matrix.card_symplecticGroup_field,
    hq, Fintype.card_fin, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
    one_mul, ← pow_mul, ← pow_mul, ← pow_mul]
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
  have h := simplePrimeOnce_psp_four_two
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
`²A_r(q) = PSU(r + 1, q)` for `q > 2`. -/
theorem bciNoteClockConjecture_of_lie_ne_ABC (hC : TauCeti.ClassificationStatement.{0})
    (hO : SporadicOrders) (hB : TwoTransitiveOrderBound)
    (hL : ∀ n, AlmostSquarefree n → ¬ n.Prime → 4 < n → ∀ i : TauCeti.ValidLieTypeIndex,
      (∀ r q, i.1 ≠ .A r q) → (∀ r q, i.1 ≠ .C r q) → (∀ q, i.1 ≠ .B 2 q) →
        (∀ r q, i.1 = .twistedA r q → q.card ≤ 2) → SimplePrimeOnce i.Group n) :
    BCINoteClockConjecture :=
  bciNoteClockConjecture_of_lie_ne_AC_twistedA hC hO hB fun n hn hp h4 i hA hC' _ hA' => by
    obtain ⟨i, hv⟩ := i
    by_cases h : ∃ q, i = .B 2 q
    · obtain ⟨q, rfl⟩ := h
      exact simplePrimeOnce_lie_B_two_all hn hv
    · exact hL n hn hp h4 ⟨i, hv⟩ hA hC' (fun q hq => h ⟨q, hq⟩) hA'

end OrbitCover.Squarefree
