module

public import MusicConjectures.Chords.SandpileTorusTriads
public import MusicConjectures.Chords.SandpileNoteCount

/-!
# H₂, the torus types: the notes at the levels, from the odd ones

Rows T2–T5 of `notes/problems/sandpile-h2-lean.md` for the notes (`N = 𝔸`, `n₀ = 1`), as far as
the steps reach: torus §4′.

* **T3, the count** (`relIndex_levelSub_one_succ`): `[I_b 𝔸 : I_(b+1) 𝔸] = 3^(2d_(b+1) − 1)`
  for `b ≥ 1`, as for the triads (`SandpileTorusColon.lean`), with `𝔹 = 𝔸 + ℤ₃u`
  (`exists_sub_constHom_mul_u_mem`) in place of `𝔹 = ℤ₃ + M`: the pairs `(s, t)` with
  `z(x₂ us + x₁ ut) ∈ I 𝔸` grow by 3 from one level to the next (`kSetA_succ_eq_map`) and hold
  `3^b ℤ₃²` (`kSetA_index_ne_zero`).
* **T2** (`index_nsmul_three_quot_one`, `card_torsionBy_three_quot_one`): `|Q_a(𝔸)/3| = 3^(2d_a)`,
  so `Q_a(𝔸)` has `2d_a − 1` parts for `a ≥ 2`. Modulo 3, `𝔸` is the pairs of branches with the
  same constant term and opposite coefficients of `u` and `v` (`exists_mem_lineSub_one_branch`,
  `coeff_one_branch_of_mem_lineSub_one`); the level `I_a 𝔸` is seen at the orders `d`, `d + 1`
  only through `z x₁` and the line of `z² x₁` (`noteCoord_z_mul_mul`), so `2d_a` coordinates
  (`noteCoord`) identify `Q_a(𝔸)/3` with `F₃^(2d_a)` (`exists_sub_three_mul_mem_levelSub_one`,
  `exists_noteCoord_eq`).
* **The odd steps** (`ker_quotientMap_level_one`): for odd `b`, `Q_(b+1)(𝔸) → Q_b(𝔸)` has kernel
  the 3-torsion, from the inclusion of torus §4′ (`step_level_modules`) and the count.
* **The base**: `Q_1(𝔸)` has type `(2, 1)` (the note graph on 3 notes, Theorem H's count,
  `card_torsionBy_quot_one_level_one`), hence `Q_2(𝔸)` has type `(3, 2, 1, 1, 1)`.
* **The even levels from the odd ones** (`card_torsionBy_quot_one_level_of_odd`): if `Q_b(𝔸)`
  has the torus type `noteHead b + torusTail b` at every odd `b ≥ 3`, it has it at every level
  `a ≥ 2`. The odd levels are torus §4″, still on paper here.

Ours (elementary).
-/

@[expose] public section

open PowerSeries AddCommGroup IsLocalRing

namespace Sandpile

namespace CurveRing

/-- `𝔹 = 𝔸 + ℤ₃ u`. -/
theorem exists_sub_constHom_mul_u_mem (b : CurveRing) : ∃ l, b - constHom l * u ∈ lineSub 1 := by
  obtain ⟨l₁, l₂, t, rfl⟩ := exists_eq_const_add b
  refine ⟨l₂, (mem_lineSub).2 ⟨l₁, Ideal.mem_span_singleton'.2 ⟨t, ?_⟩⟩⟩
  rw [constHom_apply]; ring

theorem constHom_mem_lineSub_one (l : ℤ_[3]) : constHom l ∈ lineSub 1 :=
  (mem_lineSub).2 ⟨l, by simp [constHom_apply]⟩

/-- `(s, t) ↦ z p u s + z q u t`. -/
noncomputable def pairHomU (p q : CurveRing) : ℤ_[3] × ℤ_[3] →+ CurveRing where
  toFun st := z * p * (u * constHom st.1) + z * q * (u * constHom st.2)
  map_zero' := by simp
  map_add' a b := by simp; ring

theorem pairHomU_apply (p q : CurveRing) (st : ℤ_[3] × ℤ_[3]) :
    pairHomU p q st = z * p * (u * constHom st.1) + z * q * (u * constHom st.2) := rfl

theorem pairSub_one_le_zSpan (p q : CurveRing) : pairSub 1 p q ≤ zSpan p q := by
  rintro _ ⟨a, -, b, -, rfl⟩
  exact mem_zSpan.2 ⟨a, b, rfl⟩

theorem zSpan_eq_sup_one (p q : CurveRing) :
    zSpan p q = pairSub 1 p q ⊔ (pairHomU p q).range := by
  apply le_antisymm
  · intro y hy
    obtain ⟨c, d, rfl⟩ := mem_zSpan.1 hy
    obtain ⟨l, hl⟩ := exists_sub_constHom_mul_u_mem c
    obtain ⟨l', hl'⟩ := exists_sub_constHom_mul_u_mem d
    have : z * p * c + z * q * d = (z * p * (c - constHom l * u) + z * q * (d - constHom l' * u)) +
        pairHomU p q (l, l') := by rw [pairHomU_apply]; ring
    rw [this]
    exact AddSubgroup.add_mem_sup ⟨_, hl, _, hl', rfl⟩ ⟨_, rfl⟩
  · refine sup_le (pairSub_one_le_zSpan p q) ?_
    rintro _ ⟨st, rfl⟩
    exact mem_zSpan.2 ⟨_, _, rfl⟩

/-- The pairs `(s, t)` with `z p u s + z q u t ∈ z (p𝔸 + q𝔸)`. -/
noncomputable def kSetA (p q : CurveRing) : AddSubgroup (ℤ_[3] × ℤ_[3]) :=
  (pairSub 1 p q).comap (pairHomU p q)

theorem relIndex_pairSub_one_zSpan (p q : CurveRing) :
    (pairSub 1 p q).relIndex (zSpan p q) = (kSetA p q).index := by
  rw [zSpan_eq_sup_one, AddSubgroup.relIndex_sup_left, kSetA, AddSubgroup.index_comap]

theorem mem_kSetA_iff {p q : CurveRing}
    (hsyz : ∀ c d : CurveRing, c * p + d * q = 0 → ∃ r, c = r * q ∧ d = -(r * p))
    (st : ℤ_[3] × ℤ_[3]) :
    st ∈ kSetA p q ↔
      ∃ r, u * constHom st.1 - r * q ∈ lineSub 1 ∧ u * constHom st.2 + r * p ∈ lineSub 1 := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [pairHomU_apply] at hab
    have h0 : (u * constHom st.1 - a) * p + (u * constHom st.2 - b) * q = 0 := by
      apply mul_left_cancel₀ z_ne_zero
      linear_combination hab
    obtain ⟨r, hr₁, hr₂⟩ := hsyz _ _ h0
    exact ⟨r, by rwa [show u * constHom st.1 - r * q = a by linear_combination hr₁],
      by rwa [show u * constHom st.2 + r * p = b by linear_combination hr₂]⟩
  · rintro ⟨r, h₁, h₂⟩
    exact ⟨_, h₁, _, h₂, by rw [pairHomU_apply]; ring⟩

/-- An integer `s` with `u s − 3 w ∈ 𝔸` is a multiple of 3. -/
theorem exists_eq_three_mul_of_mem_one {s : ℤ_[3]} {w : CurveRing}
    (h : u * constHom s - 3 * w ∈ lineSub 1) : ∃ σ, s = 3 * σ := by
  apply exists_eq_three_mul
  obtain ⟨l, c, hc⟩ := exists_eq_of_mem_lineSub h
  obtain ⟨w', hw', hw0, -⟩ := exists_branchU_z_eq
  have hV := congrArg branchV hc
  have hU := congrArg branchU hc
  simp only [map_sub, map_mul, map_add, map_ofNat, three_eq_zero_series, zero_mul, sub_zero,
    branchV_u, branchU_u, constHom_apply, branchU_const, branchV_const, branchV_z, hw',
    mul_one] at hV hU
  -- on the branch `u = 0`: `0 = l + v c`
  have hl : red l = 0 := by
    have := congrArg constantCoeff hV
    simpa using this.symm
  have hc0 : constantCoeff (branchV c) = 0 := by
    have := congrArg (coeff 1) hV
    simp [hl, coeff_succ_X_mul] at this
    exact this.symm
  rw [hl, map_zero, zero_add] at hU
  have := congrArg (coeff 1) hU
  rw [coeff_succ_X_mul, mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_C,
    constantCoeff_branchU_eq_branchV, hc0, mul_zero] at this
  exact this

/-- **The notes' pairs grow by 3 along a level step**, as the triads' do. -/
theorem kSetA_succ_eq_map {b : ℕ} (hb : 1 ≤ b) :
    kSetA (xp (mulPiPow b (2, -1))) (xp (3 • mulPiPow b (1, 0))) =
      (kSetA (xp (mulPiPow b (2, -1))) (xp (mulPiPow b (1, 0)))).map triple₁ := by
  set x₁ := xp (mulPiPow b (1, 0))
  set x₂ := xp (mulPiPow b (2, -1))
  have hy : xp (3 • mulPiPow b (1, 0)) = (3 + 3 * (z * x₁) + (z * x₁) ^ 2) * x₁ := xp_three_mul _
  have hdiff (r : CurveRing) : r * xp (3 • mulPiPow b (1, 0)) - 3 * (r * x₁) =
      z * (r * x₁ * (3 * x₁ + z * x₁ ^ 2)) := by rw [hy]; ring
  ext ⟨s, t⟩
  rw [mem_kSetA_iff (syz_level_succ hb), AddSubgroup.mem_map]
  constructor
  · rintro ⟨r, h₁, h₂⟩
    have h₃ : u * constHom s - 3 * (r * x₁) ∈ lineSub 1 := by
      have := (lineSub 1).add_mem h₁ (z_mul_mem_lineSub 1 (r * x₁ * (3 * x₁ + z * x₁ ^ 2)))
      rwa [← hdiff, sub_add_sub_cancel] at this
    obtain ⟨σ, rfl⟩ := exists_eq_three_mul_of_mem_one h₃
    refine ⟨(σ, t), (mem_kSetA_iff (syz_level hb) _).2 ⟨r, ?_, h₂⟩, by simp⟩
    refine mem_lineSub_of_three_mul (Or.inl rfl) ?_
    rw [show 3 * (u * constHom σ - r * x₁) = u * constHom (3 * σ) - 3 * (r * x₁) by
      rw [map_mul, map_ofNat]; ring]
    exact h₃
  · rintro ⟨⟨σ, t'⟩, hmem, hst⟩
    simp only [triple₁_apply, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨r, h₁, h₂⟩ := (mem_kSetA_iff (syz_level hb) _).1 hmem
    refine ⟨r, ?_, h₂⟩
    have := (lineSub 1).sub_mem ((lineSub 1).nsmul_mem h₁ 3)
      (z_mul_mem_lineSub 1 (r * x₁ * (3 * x₁ + z * x₁ ^ 2)))
    convert this using 1
    rw [← hdiff, nsmul_eq_mul, map_mul, map_ofNat]
    push_cast; ring

/-- **The notes' pairs of a level have finite index**: they hold `3^b ℤ₃²`. -/
theorem kSetA_index_ne_zero {b : ℕ} (hb : 1 ≤ b) :
    (kSetA (xp (mulPiPow b (2, -1))) (xp (mulPiPow b (1, 0)))).index ≠ 0 := by
  obtain ⟨r₁, hr₁⟩ := exists_mul_xp_level_sub_mem b
  obtain ⟨w₁, hw₁⟩ := Ideal.mem_span_singleton'.1 hr₁
  obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton'.1 (xp_level_two_neg_one b)
  obtain ⟨c₃, hc₃⟩ := Ideal.mem_span_singleton'.1 u_sq_sub_mem
  set x₁ := xp (mulPiPow b (1, 0))
  set x₂ := xp (mulPiPow b (2, -1))
  set K := kSetA x₂ x₁
  have hzmem (w : CurveRing) : w * z ∈ lineSub 1 :=
    mul_comm z w ▸ z_mul_mem_lineSub 1 w
  -- `r = l r₁` gives `(0, −3^b l)`
  have E₂ (l : ℤ_[3]) : ((0 : ℤ_[3]), -(3 ^ b * l)) ∈ K := by
    refine (mem_kSetA_iff (syz_level hb) _).2 ⟨constHom l * r₁, ?_, ?_⟩
    · refine (mem_lineSub).2 ⟨-(3 ^ b * l), Ideal.mem_span_singleton'.2
        ⟨-(constHom l * w₁), ?_⟩⟩
      rw [← constHom_apply]
      simp only [map_zero, map_neg, map_mul, map_pow, map_ofNat]
      linear_combination -(constHom l) * hw₁
    · have : u * constHom (-(3 ^ b * l)) + constHom l * r₁ * x₂ =
          (constHom l * (r₁ * w₂ + u * w₁)) * z := by
        simp only [map_neg, map_mul, map_pow, map_ofNat]
        linear_combination -(constHom l * r₁) * hw₂ - constHom l * u * hw₁
      rw [this]; exact hzmem _
  -- `r = l u r₁` gives `(3^b l, −3^(b+1) l)`
  have E₁ (l : ℤ_[3]) : (3 ^ b * l, -(3 ^ (b + 1) * l)) ∈ K := by
    refine (mem_kSetA_iff (syz_level hb) _).2 ⟨constHom l * u * r₁, ?_, ?_⟩
    · have : u * constHom (3 ^ b * l) - constHom l * u * r₁ * x₁ =
          (-(constHom l * u * w₁)) * z := by
        simp only [map_mul, map_pow, map_ofNat]
        linear_combination constHom l * u * hw₁
      rw [this]; exact hzmem _
    · refine (mem_lineSub).2 ⟨-(3 ^ (b + 1) * l), Ideal.mem_span_singleton'.2
        ⟨constHom l * (u * r₁ * w₂ + u ^ 2 * w₁ + 3 ^ b * c₃), ?_⟩⟩
      rw [← constHom_apply]
      simp only [map_neg, map_mul, map_pow, map_ofNat]
      linear_combination constHom l * u * r₁ * hw₂ + constHom l * u ^ 2 * hw₁ +
        constHom l * 3 ^ b * hc₃
  -- `K` holds `3^b ℤ₃²`.
  set S := (PadicInt.toZModPow (p := 3) b).toAddMonoidHom.ker
  have hS : (S.prod S) ≤ K := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs' : s ∈ RingHom.ker (PadicInt.toZModPow (p := 3) b) := hs
    have ht' : t ∈ RingHom.ker (PadicInt.toZModPow (p := 3) b) := ht
    rw [PadicInt.ker_toZModPow] at hs' ht'
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hs'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
    simp only [Nat.cast_ofNat]
    have : ((a * (3 : ℤ_[3]) ^ b), (c * (3 : ℤ_[3]) ^ b)) =
        (3 ^ b * a, -(3 ^ (b + 1) * a)) + ((0 : ℤ_[3]), -(3 ^ b * (-(3 * a) - c))) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, add_zero]; ring
      · simp only [Prod.snd_add]; ring
    rw [this]
    exact K.add_mem (E₁ _) (E₂ _)
  have hSfin : S.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  refine fun h0 => ?_
  have := AddSubgroup.index_dvd_of_le hS
  rw [h0, AddSubgroup.index_prod] at this
  exact mul_ne_zero hSfin hSfin (Nat.eq_zero_of_zero_dvd this)

/-- **T3 for the notes, the count**: `[I_b 𝔸 : I_(b+1) 𝔸] = 3^(2 d_(b+1) − 1)`, `b ≥ 1`. -/
theorem relIndex_levelSub_one_succ {b : ℕ} (hb : 1 ≤ b) :
    (levelSub 1 (level (b + 1))).relIndex (levelSub 1 (level b)) =
      3 ^ (2 * branchOrder (b + 1) - 1) := by
  set x₁ := xp (mulPiPow b (1, 0))
  set x₂ := xp (mulPiPow b (2, -1))
  set y := xp (3 • mulPiPow b (1, 0))
  have hA : levelSub 1 (level b) = pairSub 1 x₂ x₁ := by
    rw [level_eq, levelSub_closure_pair]
  have hA' : levelSub 1 (level (b + 1)) = pairSub 1 x₂ y := by
    rw [level_succ_eq, levelSub_closure_pair]
  have hJ : idealOf (level b) = Ideal.span {x₂, x₁} := by rw [level_eq, idealOf_closure_pair]
  have hJ' : idealOf (level (b + 1)) = Ideal.span {x₂, y} := by
    rw [level_succ_eq, idealOf_closure_pair]
  have hB : (zSpan x₂ y).relIndex (zSpan x₂ x₁) = 3 ^ (2 * branchOrder (b + 1) - 2) := by
    rw [zSpan_eq_map, zSpan_eq_map, AddSubgroup.relIndex_map_map_of_injective _ _
      mulLeft_z_injective, ← hJ, ← hJ']
    exact relIndex_idealOf_level_succ hb
  have hBle : zSpan x₂ y ≤ zSpan x₂ x₁ := by
    rw [zSpan_eq_map, zSpan_eq_map, ← hJ, ← hJ']
    refine AddSubgroup.map_mono fun w hw => ?_
    exact (mem_idealOf_level_iff hb w).2 (Ideal.mul_mem_left _ _ hw)
  have hk : (pairSub 1 x₂ x₁).relIndex (zSpan x₂ x₁) = (kSetA x₂ x₁).index :=
    relIndex_pairSub_one_zSpan _ _
  have hk' : (pairSub 1 x₂ y).relIndex (zSpan x₂ y) = (kSetA x₂ x₁).index * 3 := by
    rw [relIndex_pairSub_one_zSpan, kSetA_succ_eq_map hb,
      AddSubgroup.index_map_of_injective _ triple₁_injective, index_range_triple₁]
  have hk0 := kSetA_index_ne_zero hb
  have hle : pairSub 1 x₂ y ≤ pairSub 1 x₂ x₁ := by
    rw [← hA, ← hA']; exact levelSub_mono 1 (level_succ_le b)
  have e₁ := AddSubgroup.relIndex_mul_relIndex _ _ _ hle (pairSub_one_le_zSpan x₂ x₁)
  have e₂ := AddSubgroup.relIndex_mul_relIndex _ _ _ (pairSub_one_le_zSpan x₂ y) hBle
  rw [hA, hA']
  rw [← e₂, hk, hk', hB] at e₁
  have hd : 2 ≤ branchOrder (b + 1) := two_le_branchOrder (by omega)
  have h3 : 3 ^ (2 * branchOrder (b + 1) - 1) = 3 * 3 ^ (2 * branchOrder (b + 1) - 2) := by
    rw [← pow_succ']; congr 1; omega
  rw [h3]
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk0) ?_
  rw [e₁]; ring


theorem coeff_one_mul' (P Q : (ZMod 3)⟦X⟧) :
    coeff 1 (P * Q) = constantCoeff P * coeff 1 Q + coeff 1 P * constantCoeff Q := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp [coeff_zero_eq_constantCoeff_apply]

/-- On `𝔸`, the coefficients of `u` and of `v` are opposite. -/
theorem coeff_one_branch_of_mem_lineSub_one {b : CurveRing} (hb : b ∈ lineSub 1) :
    coeff 1 (branchU b) + coeff 1 (branchV b) = 0 := by
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub hb
  obtain ⟨w, hw, hw0, -⟩ := exists_branchU_z_eq
  simp only [map_add, map_mul, mul_one, branchU_const, branchV_const, hw, branchV_z, coeff_C,
    one_ne_zero, ↓reduceIte, zero_add]
  rw [mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, hw0,
    constantCoeff_branchU_eq_branchV]
  simp

/-- **Elements of `𝔸` with given branches**: the constant terms agree and the coefficients of
`u` and `v` are opposite; nothing else is asked. -/
theorem exists_mem_lineSub_one_branch (α₀ α₁ : ZMod 3) (P R : (ZMod 3)⟦X⟧) :
    ∃ m ∈ lineSub 1, branchU m = C α₀ - X * C α₁ + X ^ 2 * P ∧
      branchV m = C α₀ + X * C α₁ + X ^ 2 * R := by
  obtain ⟨w, hw, hw0, hw1⟩ := exists_branchU_z_eq
  have hwinv : w * (-(1 - X)) = 1 := by linear_combination -hw1
  obtain ⟨c, hcU, hcV⟩ := exists_branch_eq ((-(1 - X)) * (-(C α₁) + X * P)) (C α₁ + X * R) (by
    simp)
  obtain ⟨l, hl⟩ := ZMod.ringHom_surjective red α₀
  refine ⟨constHom l + z * c, (lineSub 1).add_mem ((mem_lineSub).2 ⟨l, by simp [constHom_apply]⟩)
    (z_mul_mem_lineSub 1 c), ?_, ?_⟩
  · rw [map_add, map_mul, constHom_apply, branchU_const, hl, hw, hcU]
    linear_combination X * (-(C α₁) + X * P) * hwinv
  · rw [map_add, map_mul, constHom_apply, branchV_const, hl, branchV_z, hcV]
    ring

/-- The target of the notes' coordinates: the constant term, the coefficient of `v`, the
coefficients `2, …, d − 1` of both branches, and two combinations of those of orders `d`, `d+1`. -/
abbrev NoteCoords (d : ℕ) : Type :=
  ZMod 3 × ZMod 3 × (Fin (d - 2) → ZMod 3) × (Fin (d - 2) → ZMod 3) × ZMod 3 × ZMod 3

/-- The notes' coordinates, for the constants `p₀, q₀, κ` of a level. -/
noncomputable def noteCoord (d : ℕ) (p₀ q₀ κ : ZMod 3) : CurveRing →+ NoteCoords d where
  toFun b := (coeff 0 (branchV b), coeff 1 (branchV b),
    fun i : Fin (d - 2) => coeff ((i : ℕ) + 2) (branchU b),
    fun i : Fin (d - 2) => coeff ((i : ℕ) + 2) (branchV b),
    q₀ * coeff d (branchU b) + p₀ * coeff d (branchV b),
    κ * coeff d (branchV b) + q₀ * coeff (d + 1) (branchU b) - p₀ * coeff (d + 1) (branchV b))
  map_zero' := by ext <;> simp
  map_add' b b' := by ext <;> simp <;> ring

theorem noteCoord_apply (d : ℕ) (p₀ q₀ κ : ZMod 3) (b : CurveRing) :
    noteCoord d p₀ q₀ κ b = (coeff 0 (branchV b), coeff 1 (branchV b),
      fun i : Fin (d - 2) => coeff ((i : ℕ) + 2) (branchU b),
      fun i : Fin (d - 2) => coeff ((i : ℕ) + 2) (branchV b),
      q₀ * coeff d (branchU b) + p₀ * coeff d (branchV b),
      κ * coeff d (branchV b) + q₀ * coeff (d + 1) (branchU b) -
        p₀ * coeff (d + 1) (branchV b)) := rfl

theorem noteCoord_eq_zero_of_dvd {d : ℕ} {p₀ q₀ κ : ZMod 3} {b : CurveRing}
    (hU : (X : (ZMod 3)⟦X⟧) ^ (d + 2) ∣ branchU b) (hV : (X : (ZMod 3)⟦X⟧) ^ (d + 2) ∣ branchV b) :
    noteCoord d p₀ q₀ κ b = 0 := by
  have hU' := X_pow_dvd_iff.1 hU
  have hV' := X_pow_dvd_iff.1 hV
  rw [noteCoord_apply]
  refine Prod.ext (hV' _ (by omega)) (Prod.ext (hV' _ (by omega)) (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext ?_ ?_))))
  · funext i; exact hU' _ (by omega)
  · funext i; exact hV' _ (by omega)
  · simp [hU' d (by omega), hV' d (by omega)]
  · simp [hU' (d + 1) (by omega), hV' d (by omega), hV' (d + 1) (by omega)]

theorem noteCoord_three_mul (d : ℕ) (p₀ q₀ κ : ZMod 3) (b : CurveRing) :
    noteCoord d p₀ q₀ κ (3 * b) = 0 := by
  have h3 : (3 : (ZMod 3)⟦X⟧) = 0 := three_eq_zero_series
  rw [noteCoord_apply]
  ext i <;> simp [map_mul, map_ofNat, h3]

section Level

variable {d : ℕ} {x₁ : CurveRing} {p q w : (ZMod 3)⟦X⟧}

/-- The coordinates of `z x₁ m`, `m ∈ 𝔸`, for `x₁` of order `d − 1` on both branches: only the
orders `d`, `d + 1` show, and both combinations vanish. -/
theorem noteCoord_z_mul_mul (hd : 2 ≤ d) (hU : branchU x₁ = X ^ (d - 1) * p)
    (hV : branchV x₁ = X ^ (d - 1) * q) (hw : branchU z = X * w) (hw0 : constantCoeff w = -1)
    {κ : ZMod 3} (hκ : κ * constantCoeff q = constantCoeff p * coeff 1 q -
      constantCoeff q * coeff 1 (w * p))
    {m : CurveRing} (hm : m ∈ lineSub 1) :
    noteCoord d (constantCoeff p) (constantCoeff q) κ (z * x₁ * m) = 0 := by
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub hm
  have hdd : (X : (ZMod 3)⟦X⟧) ^ d = X * X ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have eU : branchU (z * x₁ * (mk (const l) * 1 + z * c)) =
      X ^ d * (C (red l) * (w * p) + X * (w * p * (w * branchU c))) := by
    simp only [map_mul, map_add, mul_one, branchU_const, hw, hU]
    rw [hdd]; ring
  have eV : branchV (z * x₁ * (mk (const l) * 1 + z * c)) =
      X ^ d * (C (red l) * q + X * (q * branchV c)) := by
    simp only [map_mul, map_add, mul_one, branchV_const, branchV_z, hV]
    rw [hdd]; ring
  have hc := constantCoeff_branchU_eq_branchV c
  rw [noteCoord_apply, eU, eV]
  have hlow (k : ℕ) (hk : k < d) (A : (ZMod 3)⟦X⟧) : coeff k (X ^ d * A) = 0 := by
    rw [coeff_X_pow_mul']; simp [show ¬ d ≤ k by omega]
  have h0 : (0 : ℕ) < d := by omega
  have h1 : (1 : ℕ) < d := by omega
  refine Prod.ext (hlow 0 h0 _) (Prod.ext (hlow 1 h1 _) (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext ?_ ?_))))
  · funext i; exact hlow _ (by omega) _
  · funext i; exact hlow _ (by omega) _
  · simp only [coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self, Prod.snd_zero, Prod.fst_zero,
      coeff_zero_eq_constantCoeff_apply, map_mul, map_add, constantCoeff_C,
      constantCoeff_X, zero_mul, add_zero, hw0]
    ring
  · simp only [coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self, show d ≤ d + 1 by omega,
      show d + 1 - d = 1 by omega, coeff_zero_eq_constantCoeff_apply, map_add, map_mul,
      Prod.snd_zero, constantCoeff_X, zero_mul, add_zero, coeff_C_mul, coeff_succ_X_mul,
      hw0, hc]
    linear_combination (red l) * hκ

end Level

section Level

variable {a : ℕ}

/-- The constants of the level `a`: `x₁` has branches `X^(d−1) p`, `X^(d−1) q`. -/
theorem noteCoord_levelSub (ha : 2 ≤ a) {p q w : (ZMod 3)⟦X⟧}
    (hU : branchU (xp (mulPiPow a (1, 0))) = X ^ (branchOrder a - 1) * p)
    (hV : branchV (xp (mulPiPow a (1, 0))) = X ^ (branchOrder a - 1) * q)
    (hw : branchU z = X * w) (hw0 : constantCoeff w = -1)
    {κ : ZMod 3} (hκ : κ * constantCoeff q = constantCoeff p * coeff 1 q -
      constantCoeff q * coeff 1 (w * p))
    {y : CurveRing} (hy : y ∈ levelSub 1 (level a)) :
    noteCoord (branchOrder a) (constantCoeff p) (constantCoeff q) κ y = 0 := by
  rw [level_eq, levelSub_closure_pair] at hy
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hy
  have hd := branchOrder_add_two_le_succ ha
  have hd2 : 2 ≤ branchOrder a := le_trans (by decide) (branchOrder_mono (show 1 ≤ a by omega))
  rw [map_add, noteCoord_z_mul_mul hd2 hU hV hw hw0 hκ hm₂, add_zero]
  obtain ⟨⟨P, hP⟩, ⟨R, hR⟩⟩ := dvd_branch_xp_two_neg_one a
  have hpow : (X : (ZMod 3)⟦X⟧) ^ (branchOrder (a + 1) - 1) =
      X ^ (branchOrder a + 1) * X ^ (branchOrder (a + 1) - 1 - (branchOrder a + 1)) := by
    rw [← pow_add]; congr 1; omega
  refine noteCoord_eq_zero_of_dvd ⟨w * X ^ (branchOrder (a + 1) - 1 - (branchOrder a + 1)) * P *
    branchU m₁, ?_⟩ ⟨X ^ (branchOrder (a + 1) - 1 - (branchOrder a + 1)) * R * branchV m₁, ?_⟩
  · rw [map_mul, map_mul, hw, hP, hpow, pow_succ]; ring
  · rw [map_mul, map_mul, branchV_z, hR, hpow, pow_succ]; ring

/-- **What the notes' coordinates do not see is `3𝔸 + I_a 𝔸`.** -/
theorem exists_sub_three_mul_mem_levelSub_one (ha : 2 ≤ a) {p q w : (ZMod 3)⟦X⟧}
    (hU : branchU (xp (mulPiPow a (1, 0))) = X ^ (branchOrder a - 1) * p)
    (hV : branchV (xp (mulPiPow a (1, 0))) = X ^ (branchOrder a - 1) * q)
    (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0)
    (hw : branchU z = X * w) (hw0 : constantCoeff w = -1)
    {κ : ZMod 3} (hκ : κ * constantCoeff q = constantCoeff p * coeff 1 q -
      constantCoeff q * coeff 1 (w * p))
    {b : CurveRing} (hb : b ∈ lineSub 1)
    (h : noteCoord (branchOrder a) (constantCoeff p) (constantCoeff q) κ b = 0) :
    ∃ t ∈ lineSub 1, b - 3 * t ∈ levelSub 1 (level a) := by
  set d := branchOrder a
  set x₁ := xp (mulPiPow a (1, 0))
  have hd2 : 2 ≤ d := le_trans (by decide) (branchOrder_mono (show 1 ≤ a by omega))
  set p₀ := constantCoeff p
  set q₀ := constantCoeff q
  have h' := h
  rw [noteCoord_apply] at h'
  simp only [Prod.mk_eq_zero] at h'
  obtain ⟨h0, h1, hmU, hmV, hf₁, -⟩ := h'
  have h1U : coeff 1 (branchU b) = 0 := by
    have := coeff_one_branch_of_mem_lineSub_one hb; rw [h1] at this; simpa using this
  have h0U : coeff 0 (branchU b) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_branchU_eq_branchV,
      ← coeff_zero_eq_constantCoeff_apply, h0]
  have hlowU : (X : (ZMod 3)⟦X⟧) ^ d ∣ branchU b := X_pow_dvd_iff.2 fun m hm => by
    rcases m with _ | _ | i
    · exact h0U
    · exact h1U
    · exact congrFun hmU ⟨i, by omega⟩
  have hlowV : (X : (ZMod 3)⟦X⟧) ^ d ∣ branchV b := X_pow_dvd_iff.2 fun m hm => by
    rcases m with _ | _ | i
    · exact h0
    · exact h1
    · exact congrFun hmV ⟨i, by omega⟩
  obtain ⟨P, hP⟩ := hlowU
  obtain ⟨R, hR⟩ := hlowV
  rw [hP, hR, coeff_X_pow_mul', coeff_X_pow_mul'] at hf₁
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at hf₁
  -- first step: remove `λ z x₁`
  obtain ⟨l, hl⟩ := ZMod.ringHom_surjective red (constantCoeff R * q₀⁻¹)
  have hdd : (X : (ZMod 3)⟦X⟧) ^ d = X * X ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  set b' := b - z * x₁ * constHom l
  have hb'U : branchU b' = X ^ d * (P - C (red l) * (w * p)) := by
    simp only [b', map_sub, map_mul, hP, hw, hU, constHom_apply, branchU_const]
    rw [hdd]; ring
  have hb'V : branchV b' = X ^ d * (R - C (red l) * q) := by
    simp only [b', map_sub, map_mul, hR, branchV_z, hV, constHom_apply, branchV_const]
    rw [hdd]; ring
  have hq₀ : q₀ * q₀⁻¹ = 1 := mul_inv_cancel₀ hq
  have hp₀ : p₀ * p₀⁻¹ = 1 := mul_inv_cancel₀ hp
  have hc1 : X ∣ P - C (red l) * (w * p) := by
    rw [X_dvd_iff, map_sub, map_mul, map_mul, constantCoeff_C, hw0, hl]
    linear_combination q₀⁻¹ * hf₁ - constantCoeff P * hq₀
  have hc2 : X ∣ R - C (red l) * q := by
    rw [X_dvd_iff, map_sub, map_mul, constantCoeff_C, hl]
    linear_combination -(constantCoeff R) * hq₀
  obtain ⟨P', hP'⟩ := hc1
  obtain ⟨R', hR'⟩ := hc2
  have hb'0 : noteCoord d p₀ q₀ κ b' = 0 := by
    rw [map_sub, h, noteCoord_z_mul_mul hd2 hU hV hw hw0 hκ
      ((mem_lineSub).2 ⟨l, by simp [constHom_apply]⟩), sub_zero]
  have hf₂ : q₀ * constantCoeff P' - p₀ * constantCoeff R' = 0 := by
    have := congrArg (fun x => x.2.2.2.2.2) hb'0
    simp only [noteCoord_apply, Prod.snd_zero] at this
    rw [hb'U, hb'V, hP', hR', coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul'] at this
    simp only [le_refl, ↓reduceIte, Nat.sub_self, show d ≤ d + 1 by omega,
      show d + 1 - d = 1 by omega, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_X, zero_mul, mul_zero, zero_add, coeff_succ_X_mul] at this
    linear_combination this
  -- second step: remove `z x₁ z c`
  have hww : constantCoeff (w * w * p) ≠ 0 := by
    rw [map_mul, map_mul, hw0]; simpa using hp
  obtain ⟨c, hcU, hcV⟩ := exists_branch_eq (P' * (w * w * p)⁻¹) (R' * q⁻¹) (by
    rw [map_mul, map_mul, PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_inv, map_mul,
      map_mul, hw0]
    simp only [neg_mul, one_mul, neg_neg]
    linear_combination (p₀⁻¹ * q₀⁻¹) * hf₂ - (constantCoeff P' * p₀⁻¹) * hq₀ +
      (constantCoeff R' * q₀⁻¹) * hp₀)
  set b'' := b' - z * x₁ * (z * c)
  have hU'' : branchU b'' = 0 := by
    simp only [b'', map_sub, map_mul, hb'U, hP', hw, hU, hcU]
    rw [hdd]
    linear_combination -(X * X ^ (d - 1) * X * P') * PowerSeries.mul_inv_cancel _ hww
  have hV'' : branchV b'' = 0 := by
    simp only [b'', map_sub, map_mul, hb'V, hR', branchV_z, hV, hcV]
    rw [hdd]
    linear_combination -(X * X ^ (d - 1) * X * R') * PowerSeries.mul_inv_cancel _ hq
  obtain ⟨t, ht⟩ := (branchU_eq_zero_and_branchV_eq_zero_iff b'').1 ⟨hU'', hV''⟩
  have hb'' : b'' ∈ lineSub 1 := by
    refine (lineSub 1).sub_mem ((lineSub 1).sub_mem hb ?_) ?_
    · rw [show z * x₁ * constHom l = z * (x₁ * constHom l) by ring]
      exact z_mul_mem_lineSub 1 _
    · rw [show z * x₁ * (z * c) = z * (x₁ * (z * c)) by ring]
      exact z_mul_mem_lineSub 1 _
  refine ⟨t, mem_lineSub_of_three_mul (Or.inl rfl) (ht ▸ hb''), ?_⟩
  have e : b - 3 * t = z * x₁ * constHom l + z * x₁ * (z * c) := by
    rw [← ht]; simp only [b'', b']; ring
  rw [e, level_eq, levelSub_closure_pair]
  refine ⟨0, (lineSub 1).zero_mem, constHom l + z * c,
    (lineSub 1).add_mem ((mem_lineSub).2 ⟨l, by simp [constHom_apply]⟩) (z_mul_mem_lineSub 1 c),
    ?_⟩
  ring

end Level

/-- **Every value of the notes' coordinates is reached in `𝔸`.** -/
theorem exists_noteCoord_eq {d : ℕ} (hd : 2 ≤ d) {p₀ q₀ κ : ZMod 3} (hp : p₀ ≠ 0) (hq : q₀ ≠ 0)
    (y : NoteCoords d) : ∃ m ∈ lineSub 1, noteCoord d p₀ q₀ κ m = y := by
  obtain ⟨α₀, α₁, β, γ, δ₁, δ₂⟩ := y
  set y₀ := δ₁ * p₀⁻¹
  set x₀ := (δ₂ - κ * y₀) * q₀⁻¹
  let P : (ZMod 3)⟦X⟧ := PowerSeries.mk fun n =>
    if h : n < d - 2 then β ⟨n, h⟩ else if n = d - 1 then x₀ else 0
  let R : (ZMod 3)⟦X⟧ := PowerSeries.mk fun n =>
    if h : n < d - 2 then γ ⟨n, h⟩ else if n = d - 2 then y₀ else 0
  obtain ⟨m, hm, hmU, hmV⟩ := exists_mem_lineSub_one_branch α₀ α₁ P R
  refine ⟨m, hm, ?_⟩
  have cU (n : ℕ) : coeff (n + 2) (branchU m) = coeff n P := by
    rw [hmU, map_add, map_sub, coeff_C, mul_comm X, coeff_succ_mul_X, coeff_C, coeff_X_pow_mul']
    simp
  have cV (n : ℕ) : coeff (n + 2) (branchV m) = coeff n R := by
    rw [hmV, map_add, map_add, coeff_C, mul_comm X, coeff_succ_mul_X, coeff_C, coeff_X_pow_mul']
    simp
  have hd' : d = d - 2 + 2 := by omega
  have hd'' : d + 1 = d - 1 + 2 := by omega
  have e1 : coeff d (branchV m) = y₀ := by
    rw [hd', cV]; simp [R]
  have e4 : coeff d (branchU m) = 0 := by
    rw [hd', cU]; simp [P, show d - 2 ≠ d - 1 by omega]
  have e2 : coeff (d + 1) (branchU m) = x₀ := by
    rw [hd'', cU]; simp [P, show ¬ d - 1 < d - 2 by omega]
  have e3 : coeff (d + 1) (branchV m) = 0 := by
    rw [hd'', cV]; simp [R, show ¬ d - 1 < d - 2 by omega, show d - 1 ≠ d - 2 by omega]
  rw [noteCoord_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · simp [hmV]
  · simp [hmV, coeff_X_pow_mul']
  · funext i; simp only [cU, P, coeff_mk, i.2, ↓reduceDIte]
  · funext i; simp only [cV, R, coeff_mk, i.2, ↓reduceDIte]
  · simp only
    rw [e4, e1]
    simp only [mul_zero, zero_add, y₀]
    field_simp
  · simp only
    rw [e1, e2, e3]
    simp only [mul_zero, sub_zero, x₀, y₀]
    field_simp
    ring

/-- The notes' coordinates on `Q_a(𝔸)`. -/
noncomputable def coeffQA (a : ℕ) (p₀ q₀ κ : ZMod 3)
    (h : ∀ y ∈ levelSub 1 (level a), noteCoord (branchOrder a) p₀ q₀ κ y = 0) :
    Quot 1 (level a) →+ NoteCoords (branchOrder a) :=
  QuotientAddGroup.lift _ ((noteCoord (branchOrder a) p₀ q₀ κ).comp (lineSub 1).subtype)
    fun _ hw => h _ (AddSubgroup.mem_addSubgroupOf.1 hw)

/-- **T2 for the notes**: `|Q_a(𝔸)/3| = 3^(2 d_a)`, `a ≥ 2`. -/
theorem index_nsmul_three_quot_one {a : ℕ} (ha : 2 ≤ a) :
    (nsmulSubgroup (Quot 1 (level a)) 3).index = 3 ^ (2 * branchOrder a) := by
  obtain ⟨p, q, -, -, hU, hV, hp, hq, -, -⟩ := branch_xp_level a
  obtain ⟨w, hw, hw0, -⟩ := exists_branchU_z_eq
  set κ := (constantCoeff p * coeff 1 q - constantCoeff q * coeff 1 (w * p)) *
    (constantCoeff q)⁻¹
  have hκ : κ * constantCoeff q = constantCoeff p * coeff 1 q -
      constantCoeff q * coeff 1 (w * p) := by
    simp only [κ, mul_assoc, inv_mul_cancel₀ hq, mul_one]
  have hd2 : 2 ≤ branchOrder a := le_trans (by decide) (branchOrder_mono (show 1 ≤ a by omega))
  have hI := fun y hy => noteCoord_levelSub ha hU hV hw hw0 hκ (y := y) hy
  set f := coeffQA a _ _ _ hI
  have hker : f.ker = nsmulSubgroup (Quot 1 (level a)) 3 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H b =>
      rw [AddMonoidHom.mem_ker, mem_nsmulSubgroup_iff]
      change noteCoord _ _ _ _ (b : CurveRing) = 0 ↔ _
      constructor
      · intro h
        obtain ⟨t, ht, hbt⟩ := exists_sub_three_mul_mem_levelSub_one ha hU hV hp hq hw hw0 hκ b.2 h
        refine ⟨(⟨t, ht⟩ : lineSub 1), ?_⟩
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
        refine AddSubgroup.mem_addSubgroupOf.2 ?_
        have : ((-(3 • (⟨t, ht⟩ : lineSub 1)) + b : lineSub 1) : CurveRing) = b - 3 * t := by
          simp [nsmul_eq_mul]; ring
        rw [this]
        exact hbt
      · rintro ⟨y, hy⟩
        induction y using QuotientAddGroup.induction_on with
        | H c =>
          rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hy
          have h1 := hI _ (AddSubgroup.mem_addSubgroupOf.1 hy)
          have h2 : (((3 • c : lineSub 1) : CurveRing)) = 3 * c := by simp [nsmul_eq_mul]
          rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, map_add, map_neg, h2,
            noteCoord_three_mul, neg_zero, zero_add] at h1
          exact h1
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨m, hm, h⟩ := exists_noteCoord_eq hd2 hp hq y
    exact ⟨((⟨m, hm⟩ : lineSub 1) : Quot 1 (level a)), h⟩
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  rw [show 2 * branchOrder a = (branchOrder a - 2) + (branchOrder a - 2) + 4 by omega]
  ring

/-- **T2 for the notes, parts**: `Q_a(𝔸)` has `2d_a − 1` parts for `a ≥ 2`. -/
theorem card_torsionBy_three_quot_one {a : ℕ} (ha : 2 ≤ a) :
    Nat.card (AddSubgroup.torsionBy (Quot 1 (level a)) ((3 ^ 1 : ℕ) : ℤ)) =
      3 ^ (2 * branchOrder a - 1) := by
  have h := card_torsionBy_quot_mul_eq_index (Or.inl rfl) (three_pow_smul_mem_level a)
    (index_nsmul_quot_level_ne_zero (Or.inl rfl) a) 1
  rw [pow_one, index_nsmul_three_quot_one ha] at h
  have hd : 2 * branchOrder a = 2 * branchOrder a - 1 + 1 := by
    have := branchOrder_pos a; omega
  rw [hd, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h


/-- **T3 for the notes, the colon at odd levels**: for odd `b`, `3w ∈ I_(b+1) 𝔸` only for
`w ∈ I_b 𝔸` (`w ∈ 𝔸`). -/
theorem mem_levelSub_one_of_three_mul {b : ℕ} (hb : 1 ≤ b) (hodd : Odd b) {w : CurveRing}
    (hwA : w ∈ lineSub 1) (h3 : 3 * w ∈ levelSub 1 (level (b + 1))) :
    w ∈ levelSub 1 (level b) := by
  set G := lineSub 1
  set A := (levelSub 1 (level b)).addSubgroupOf G
  set A' := (levelSub 1 (level (b + 1))).addSubgroupOf G
  have hA'A : A' ≤ A := addSubgroupOf_levelSub_mono 1 (level_succ_le b)
  set T := (AddSubgroup.torsionBy (G ⧸ A') ((3 ^ 1 : ℕ) : ℤ)).comap (QuotientAddGroup.mk' A')
  have hmemT (x : G) : x ∈ T ↔ (3 : ℕ) • x ∈ A' := by
    change (x : G ⧸ A') ∈ AddSubgroup.torsionBy (G ⧸ A') ((3 ^ 1 : ℕ) : ℤ) ↔ _
    rw [pow_one, AddSubgroup.torsionBy.nsmul_iff, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff]
  have hAT : A ≤ T := by
    intro x hx
    rw [hmemT]
    have := three_mul_mem_levelSub_succ hb ((step_level_modules hb).2 hodd)
      (AddSubgroup.mem_addSubgroupOf.1 hx)
    exact AddSubgroup.mem_addSubgroupOf.2 (by simpa [nsmul_eq_mul] using this)
  have hcard : A'.relIndex T = 3 ^ (2 * branchOrder (b + 1) - 1) := by
    rw [← AddSubgroup.card_eq_relIndex_comap, card_torsionBy_three_quot_one (by omega)]
  have hstep : A'.relIndex A = 3 ^ (2 * branchOrder (b + 1) - 1) := by
    rw [AddSubgroup.relIndex_addSubgroupOf (levelSub_le_lineSub 1 _)]
    exact relIndex_levelSub_one_succ hb
  have e := AddSubgroup.relIndex_mul_relIndex _ _ _ hA'A hAT
  rw [hstep, hcard] at e
  have h1 : A.relIndex T = 1 := by
    have := e.trans (mul_one _).symm
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hTA := AddSubgroup.relIndex_eq_one.1 h1
  have hx : (⟨w, hwA⟩ : G) ∈ T := by
    rw [hmemT]
    exact AddSubgroup.mem_addSubgroupOf.2 (by simpa [nsmul_eq_mul] using h3)
  exact AddSubgroup.mem_addSubgroupOf.1 (hTA hx)

/-- **The notes' step at odd levels**: `Q_(b+1)(𝔸) → Q_b(𝔸)` has kernel the 3-torsion. -/
theorem ker_quotientMap_level_one {b : ℕ} (hb : 1 ≤ b) (hodd : Odd b) :
    (AddSubgroup.quotientMap (addSubgroupOf_levelSub_mono 1 (level_succ_le b))).ker =
      AddSubgroup.torsionBy (Quot 1 (level (b + 1))) ((3 : ℕ) : ℤ) := by
  refine AddSubgroup.ker_map_eq_torsionBy _ (fun x hx => ?_) (fun x hx => ?_)
  · have := three_mul_mem_levelSub_succ hb ((step_level_modules hb).2 hodd)
      (AddSubgroup.mem_addSubgroupOf.1 hx)
    exact AddSubgroup.mem_addSubgroupOf.2 (by simpa [nsmul_eq_mul] using this)
  · refine AddSubgroup.mem_addSubgroupOf.2 (mem_levelSub_one_of_three_mul hb hodd x.2 ?_)
    simpa [nsmul_eq_mul] using AddSubgroup.mem_addSubgroupOf.1 hx

/-- **The notes' base**: at the level `πO` the notes' quotient has type `(2, 1)` (the note
graph on the note clock of 3 notes, `card_torsionBy_lapNote_three_pow`). -/
theorem card_torsionBy_quot_one_level_one (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot 1 (level 1)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 {2, 1} j := by
  have hL : ∀ x : ℤ × ℤ, 3 ^ 1 • x ∈ toZModThree.ker := by
    intro x
    rw [AddMonoidHom.mem_ker, map_nsmul, pow_one, toZModThree_apply]
    rw [nsmul_eq_mul, Nat.cast_ofNat, show (3 : ZMod 3) = 0 from rfl, zero_mul]
  have h := card_torsionBy_lapNote_eq_quot toZModThree_surjective hL j
  rw [ker_toZModThree] at h
  rw [← h]
  have hc := card_torsionBy_lapNote_three_pow 0 1 2 rfl rfl j
  have hoffs : (fun i => toZModThree (offs i)) =
      ![0, ((1 : ℕ) : ZMod (3 ^ (0 + 1))), ((2 : ℕ) : ZMod (3 ^ (0 + 1)))] := by
    funext i
    fin_cases i <;> rfl
  rw [hoffs]
  refine hc.trans ?_
  simp [typeCount]

/-- **The notes' odd steps raise the type.** -/
theorem card_torsionBy_quot_one_succ {b : ℕ} (hb : 1 ≤ b) (hodd : Odd b) {l : Multiset ℕ}
    {N : ℕ} (hN : Multiset.card l + N = 2 * branchOrder (b + 1) - 1)
    (h : ∀ j, Nat.card (AddSubgroup.torsionBy (Quot 1 (level b)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 l j) (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot 1 (level (b + 1))) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (l.map (· + 1) + Multiset.replicate N 1) j :=
  card_torsionBy_of_step _ (AddSubgroup.quotientMap_surjective _)
    (ker_quotientMap_level_one hb hodd)
    (by rw [hN, ← card_torsionBy_three_quot_one (by omega), pow_one]) h j

/-- The notes at the level `π²O = 3O`: `(3, 2, 1, 1, 1)`. -/
theorem card_torsionBy_quot_one_level_two (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot 1 (level 2)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (noteHead 2 + torusTail 2) j := by
  rw [card_torsionBy_quot_one_succ (b := 1) le_rfl odd_one (l := {2, 1}) (N := 3)
    (by simp [branchOrder]) card_torsionBy_quot_one_level_one j]
  simp only [noteHead, torusTail]
  congr 1

/-- **The notes from the odd levels**: if `Q_b(𝔸)` has the torus type at every odd `b ≥ 3`, it
has it at every level `a ≥ 2`. -/
theorem card_torsionBy_quot_one_level_of_odd
    (hodd : ∀ b, 3 ≤ b → Odd b → ∀ j,
      Nat.card (AddSubgroup.torsionBy (Quot 1 (level b)) ((3 ^ j : ℕ) : ℤ)) =
        typeCount 3 (noteHead b + torusTail b) j)
    {a : ℕ} (ha : 2 ≤ a) (j : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot 1 (level a)) ((3 ^ j : ℕ) : ℤ)) =
      typeCount 3 (noteHead a + torusTail a) j := by
  rcases Nat.even_or_odd a with he | ho
  · obtain ⟨k, rfl⟩ := he
    rcases Nat.lt_or_ge k 2 with hk | hk
    · obtain rfl : k = 1 := by omega
      exact card_torsionBy_quot_one_level_two j
    · have hb : 3 ≤ k + k - 1 := by omega
      have hbo : Odd (k + k - 1) := ⟨k - 1, by omega⟩
      have e : k + k = k + k - 1 + 1 := by omega
      rw [e]
      have hd := branchOrder_le_succ (k + k - 1)
      have hp := branchOrder_pos (k + k - 1)
      rw [card_torsionBy_quot_one_succ (by omega) hbo
        (N := 2 * (branchOrder (k + k - 1 + 1) - branchOrder (k + k - 1)))
        (by rw [card_noteHead_add_torusTail (by omega)]; omega) (hodd _ hb hbo) j,
        torusTail_succ (by omega), Multiset.map_add, noteHead_map_add (by omega), add_assoc]
  · exact hodd a (by obtain ⟨k, rfl⟩ := ho; omega) ho j

end CurveRing

end Sandpile
