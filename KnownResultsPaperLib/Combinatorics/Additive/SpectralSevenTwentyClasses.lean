module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigitBlocks
public import KnownResults.Analysis.Matrix.ThreeProjections

/-!
# Class-size equation for 3-adic children via `ThreeProjections`

For a spectral pair `(A, B)` of size `3 * c` in `ℤ/(9 * b)` (`3 ∤ b`), fix a class `S` modulo `3`,
a child `U ⊆ S` modulo `9`, and the three classes `B_v` (`v ∈ Fin 3`) modulo `3`.
Applying `Matrix.ThreeProjections.trace_eq_third_add_nat` to the scaled blocks
`E v = (|A|⁻¹) • (block B x y z w 1 S v).submatrix f f` yields a natural number `m` such that
for every `v : Fin 3`, there is `r : ℕ` with

`|U| * |B_v| = c * m + |A| * r`.

In particular, for `60` onsets on `720 = 9 * 80` pulses (`c = 20`, `|A| = 60`), we obtain
`|A_{s,u}| * |B_t| = 20 * m + 60 * r` (`TilingCanons.card_child_mul_card_eq_720`), giving the
class-size constraints used in `notes/problems/fuglede-720.md`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Matrix UnusedPrime UnusedPrimePow LevelMatching Digits

open scoped ComplexOrder

/-- **Class-size equation for `p = 3`, `n = 1` (modulus `9 * b`).** For a class `U` modulo `9`
inside a class `S` modulo `3`, there exists `m : ℕ` such that for each `v : Fin 3`,
`|U| * |B_v| = c * m + |A| * r` for some `r : ℕ`. -/
theorem card_child_mul_card_eq_of_rowOrth {ι κ : Type*} [DecidableEq ι] {b c : ℕ} [NeZero b]
    {A : Finset ι} {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b}
    {z : ι → ZMod (3 ^ (1 + 1))} {w : κ → ZMod (3 ^ (1 + 1))}
    (hrow : RowOrth A B x y (1 + 1) z w) (hAB : A.card = B.card)
    (hA : A.card = 3 * c) (hc : c ≠ 0)
    (hsum_B : ∀ a ∈ A, ∀ a' ∈ A, z a = z a' →
      ∑ β ∈ B, cc x y a a' β = if a = a' then (A.card : ℂ) else 0)
    (u : ZMod (3 ^ (1 + 1))) :
    ∃ m : ℕ, ∀ v : Fin 3, ∃ r : ℕ,
      (cl A z 2 u).card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card =
        c * m + A.card * r := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA0 : A.card ≠ 0 := hA ▸ Nat.mul_ne_zero (by norm_num) hc
  have hAC : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hA0
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
  set S := cl A z 1 u
  set U := cl A z 2 u
  have hUS : ∀ i : U, (i : ι) ∈ S := fun i => by
    have h1 := congrArg (· % 3 ^ 1) (mem_cl.1 i.2).2
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by norm_num : 1 ≤ 2))] at h1
    exact mem_cl.2 ⟨(mem_cl.1 i.2).1, h1⟩
  let f : U → S := fun i => ⟨i, hUS i⟩
  let D : Fin 3 → Matrix U U ℂ := fun v =>
    (block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).submatrix f f
  let E : Fin 3 → Matrix U U ℂ := fun v => ((A.card : ℂ)⁻¹) • D v
  have hsq : ∀ v : Fin 3, D v * D v = (block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) *
      block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).submatrix f f := fun v => by
    ext i i'
    rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    have hf : Function.Injective f := fun i i' h => Subtype.ext (congrArg (fun u : S => (u : ι)) h)
    refine (Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun l => block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) (f i) l *
        block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l (f i')) hf.injOn).symm.trans ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    rw [show block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) (f i) l = 0 from ite_eq_right fun h => hl ?_,
      zero_mul]
    exact Finset.mem_image.2 ⟨⟨l, mem_cl.2 ⟨(mem_cl.1 l.2).1, h.symm.trans (mem_cl.1 i.2).2⟩⟩,
      Finset.mem_univ _, rfl⟩
  have hD_psd : ∀ v : Fin 3, (D v).PosSemidef := fun v => (posSemidef_block 1 S _).submatrix f
  have hE_H : ∀ v : Fin 3, (E v).IsHermitian := fun v => by
    dsimp [E]
    rw [Matrix.IsHermitian, conjTranspose_smul, (hD_psd v).isHermitian.eq]
    congr 1; simp
  have hE_psd : ∀ v : Fin 3, ∀ vec : U → ℂ, 0 ≤ RCLike.re (star vec ⬝ᵥ (E v *ᵥ vec)) := by
    intro v vec
    dsimp [E]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 : (A.card : ℂ)⁻¹ = (((A.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h1]
    change 0 ≤ ((((A.card : ℝ)⁻¹ : ℝ) : ℂ) * (star vec ⬝ᵥ (D v *ᵥ vec))).re
    rw [Complex.re_ofReal_mul]
    have hDnn : 0 ≤ (star vec ⬝ᵥ (D v *ᵥ vec)).re :=
      (Complex.nonneg_iff.1 ((hD_psd v).dotProduct_mulVec_nonneg vec)).1
    exact mul_nonneg (inv_nonneg.2 hApos.le) hDnn
  let Z : Matrix U U ℂ := E 0 - E 0 * E 0
  have hE_Z : ∀ v : Fin 3, E v - E v * E v = Z := by
    intro v
    dsimp [E, Z]
    have hdiff := congrArg (Matrix.submatrix · f f)
      (card_smul_block_sub (p := 3) (n := 1) (j := 1) hrow hAB (by norm_num) (by norm_num) u
        (w₁ := ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))) (w₀ := ((0 : ℕ) : ZMod (3 ^ (1 + 1)))) (by simp [Nat.mod_one]))
    have hmod_eq : (A.card : ℂ) • D v - D v * D v = (A.card : ℂ) • D 0 - D 0 * D 0 := by
      rw [hsq v, hsq 0]
      exact hdiff
    have hscale : ∀ w : Fin 3,
        (A.card : ℂ)⁻¹ • D w - ((A.card : ℂ)⁻¹ • D w) * ((A.card : ℂ)⁻¹ • D w) =
        ((A.card : ℂ) ^ 2)⁻¹ • ((A.card : ℂ) • D w - D w * D w) := fun w => by
      simp only [smul_mul_smul_comm, smul_sub, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [hAC]
    rw [hscale v, hscale 0, hmod_eq]
  have hE_sum : ∑ v : Fin 3, E v = 1 := by
    ext i i'
    simp only [E, D, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    have hmod_i : (z i).val % 3 ^ 2 = (z i').val % 3 ^ 2 :=
      (mem_cl.1 i.2).2.trans (mem_cl.1 i'.2).2.symm
    have hsum_v : ∑ v : Fin 3, block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) (f i) (f i') =
        ∑ β ∈ B, cc x y i i' β := by
      have hterm : ∀ v : Fin 3, block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) (f i) (f i') =
          Qj B x y w 1 (child 1 0 v.val) i i' := fun v => by
        simp only [block, Matrix.of_apply, f, child, tsub_self, pow_zero, ZMod.val_zero,
          Nat.zero_mod, zero_add, one_mul]
        exact ite_eq_left hmod_i
      rw [Finset.sum_congr rfl fun v _ => hterm v, Fin.sum_univ_eq_sum_range (fun s => Qj B x y w 1 (child 1 0 s) i i') 3]
      have hsc := sum_child (B := B) (w := w) (j := 1) (n := 1) (p := 3) (by norm_num) (by norm_num) (cc x y i i') 0
      simpa [Qj, cl, Nat.mod_one] using hsc
    rw [hsum_v]
    have hz_eq : z i = z i' := by
      apply ZMod.val_injective
      have h1 : (z i).val < 3 ^ 2 := (z i).val_lt
      have h2 : (z i').val < 3 ^ 2 := (z i').val_lt
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_i
      exact hmod_i
    rw [hsum_B i (mem_cl.1 i.2).1 i' (mem_cl.1 i'.2).1 hz_eq]
    by_cases hii : i = i'
    · subst hii; simp [hAC]
    · have hne : (i : ι) ≠ (i' : ι) := fun h => hii (Subtype.ext h)
      simp [hii, hne]
  obtain ⟨m, _, htr⟩ := Matrix.ThreeProjections.trace_eq_third_add_nat
    (by simp : Fintype.card (Fin 3) = 3) E Z hE_H hE_psd hE_Z hE_sum
  refine ⟨m, fun v => ?_⟩
  obtain ⟨r, hr⟩ := htr v
  refine ⟨r, ?_⟩
  have htr_D : (D v).trace.re = ((U.card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card : ℕ) : ℝ) := by
    have : (D v).trace = ((U.card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card : ℕ) : ℂ) := by
      simp [D, f, Matrix.trace, block, Qj_self]
    rw [this]; norm_cast
  have htr_E : (E v).trace.re = (A.card : ℝ)⁻¹ * (D v).trace.re := by
    dsimp [E]
    rw [Matrix.trace_smul, smul_eq_mul]
    have h1 : (A.card : ℂ)⁻¹ = (((A.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
  rw [htr_E, htr_D] at hr
  have hmul : ((U.card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card : ℕ) : ℝ) =
      (A.card : ℝ) * ((m : ℝ) / 3 + (r : ℝ)) := by
    field_simp [hApos.ne'] at hr ⊢
    linarith
  have hcast : ((U.card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card : ℕ) : ℝ) =
      ((c * m + A.card * r : ℕ) : ℝ) := by
    rw [hmul, hA]; push_cast; ring
  exact_mod_cast hcast

/-- **Class-size equation for 60 onsets on `720 = 9 * 80` pulses.** For any spectral pair `(A, B)`
of size `60` in `ℤ/720` and any residue `u` modulo `9`, there exists `m : ℕ` such that for each
`t : Fin 3`, `|A_u| * |B_t| = 20 * m + 60 * r` for some `r : ℕ`. -/
theorem card_child_mul_card_eq_720 {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) (u : ZMod 9) :
    ∃ m : ℕ, ∀ t : Fin 3, ∃ r : ℕ,
      (A.filter fun a => a.val % 9 = u.val).card *
        (B.filter fun b => b.val % 3 = t.val).card = 20 * m + 60 * r := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero 80 := ⟨by norm_num⟩
  have hcop : Nat.Coprime 3 80 := by norm_num
  have hAB : A.card = B.card := h.card_eq
  let e : ZMod (3 ^ (1 + 1) * 80) ≃+* ZMod 720 := ZMod.ringEquivCongr (by norm_num)
  let A' : Finset (ZMod (3 ^ (1 + 1) * 80)) := A.image e.symm
  let B' : Finset (ZMod (3 ^ (1 + 1) * 80)) := B.image e.symm
  let x : ZMod (3 ^ (1 + 1) * 80) → ZMod 80 := modB (3 ^ (1 + 1)) 80
  let y : ZMod (3 ^ (1 + 1) * 80) → ZMod 80 := fun β =>
    modB (3 ^ (1 + 1)) 80 β * (invP (3 ^ (1 + 1)) 80 : ZMod 80)
  let z : ZMod (3 ^ (1 + 1) * 80) → ZMod (3 ^ (1 + 1)) := modP (3 ^ (1 + 1)) 80
  let w : ZMod (3 ^ (1 + 1) * 80) → ZMod (3 ^ (1 + 1)) := fun β =>
    modP (3 ^ (1 + 1)) 80 β * (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))
  have hA'card : A'.card = A.card := Finset.card_image_of_injective _ e.symm.injective
  have hB'card : B'.card = B.card := Finset.card_image_of_injective _ e.symm.injective
  have hAB' : A'.card = B'.card := by rw [hA'card, hB'card, hAB]
  have hrow : RowOrth A' B' x y (1 + 1) z w :=
    rowOrth_coords hcop fun s hs s' hs' hne => by
      have hs0 : e s ∈ A := by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs; simpa using ha
      have hs'0 : e s' ∈ A := by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs'; simpa using ha
      have hne0 : e s ≠ e s' := fun h => hne (e.injective h)
      have h0 := h.symm.sum_stdAddChar_sub_eq_zero hs0 hs'0 hne0
      change ∑ t ∈ B.image e.symm, stdAddChar (t * (s - s')) = 0
      rw [Finset.sum_image e.symm.injective.injOn]
      simpa [e, map_sub, mul_comm] using h0
  have hsum_B : ∀ a ∈ A', ∀ a' ∈ A', z a = z a' →
      ∑ β ∈ B', cc x y a a' β = if a = a' then (A'.card : ℂ) else 0 := by
    intro a ha a' ha' hz
    by_cases haa : a = a'
    · subst haa; simp [cc, hAB']
    · simp only [ite_eq_right haa]
      have h0 : ∑ β ∈ B', stdAddChar ((a - a') * β) = 0 := by
        have ha0 : e a ∈ A := by obtain ⟨a0, h0, rfl⟩ := Finset.mem_image.1 ha; simpa using h0
        have ha'0 : e a' ∈ A := by obtain ⟨a0, h0, rfl⟩ := Finset.mem_image.1 ha'; simpa using h0
        have hne0 : e a ≠ e a' := fun heq => haa (e.injective heq)
        have hsp := h.symm.sum_stdAddChar_sub_eq_zero ha0 ha'0 hne0
        change ∑ β ∈ B.image e.symm, stdAddChar ((a - a') * β) = 0
        rw [Finset.sum_image e.symm.injective.injOn]
        simpa [e, map_sub, mul_comm] using hsp
      have hterm : ∀ β ∈ B', cc x y a a' β = stdAddChar ((a - a') * β) := fun β _ => by
        have hcrt := stdAddChar_eq_mul (p := 3) (e := 1 + 1) (b := 80) hcop ((a - a') * β)
        simp only [map_mul, map_sub] at hcrt
        rw [hcrt, show modP (3 ^ (1 + 1)) 80 a = modP (3 ^ (1 + 1)) 80 a' from hz]
        simp [cc, x, y, mul_assoc]
      rw [Finset.sum_congr rfl hterm]
      exact h0
  obtain ⟨m, hm⟩ := card_child_mul_card_eq_of_rowOrth hrow hAB' (c := 20)
    (by rw [hA'card, hA]) (by norm_num) hsum_B u
  have hval_e : ∀ a : ZMod 720, (e.symm a).val = a.val := fun a => by
    have : e.symm a = ((a.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by
      simp [e]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq a.val_lt (by norm_num))]
  have hcA : (cl A' z 2 u).card = (A.filter fun a => a.val % 9 = u.val).card := by
    rw [cl, ← Finset.card_image_of_injective _ e.injective]
    congr 1; ext a
    simp only [Finset.mem_image, Finset.mem_filter, A']
    have hmod_iff : ∀ a0 : ZMod 720, (z (e.symm a0)).val % 3 ^ 2 = u.val % 3 ^ 2 ↔ a0.val % 9 = u.val := fun a0 => by
      have : (z (e.symm a0)).val = a0.val % 9 := by
        have hcast : e.symm a0 = ((a0.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by simp [e]
        simp only [z, modP, hcast, map_natCast, ZMod.val_natCast]; norm_num
      rw [this, show (3 : ℕ) ^ 2 = 9 by norm_num, Nat.mod_mod, Nat.mod_eq_of_lt u.val_lt]
    constructor
    · rintro ⟨a', ⟨⟨a0, ha0, rfl⟩, hmod⟩, rfl⟩
      exact ⟨ha0, (hmod_iff a0).1 hmod⟩
    · rintro ⟨ha0, hmod⟩
      exact ⟨e.symm a, ⟨⟨a, ha0, rfl⟩, (hmod_iff a).2 hmod⟩, e.apply_symm_apply a⟩
  have hinvB_cop : (invB 3 (1 + 1) 80 * 80) % 9 = 1 := by
    have h1 : ((80 : ZMod (3 ^ (1 + 1))) * (80 : ZMod (3 ^ (1 + 1)))⁻¹) = 1 :=
      ZMod.coe_mul_inv_eq_one 80 (by norm_num)
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_mul, show (80 : ZMod (3 ^ (1 + 1))).val = 8 by decide,
      show (1 : ZMod (3 ^ (1 + 1))).val = 1 by decide] at h2
    have h3 : (invB 3 (1 + 1) 80 * 80) % 9 = (8 * invB 3 (1 + 1) 80) % 9 := by
      omega
    rw [h3]
    simpa [invB] using h2
  refine ⟨m, fun t => ?_⟩
  let v : Fin 3 := ⟨(t.val * 80) % 3, Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨r, hr⟩ := hm v
  refine ⟨r, ?_⟩
  rw [hA'card, hA, hcA] at hr
  have hcB : (cl B' w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card =
      (B.filter fun b => b.val % 3 = t.val).card := by
    rw [cl, ← Finset.card_image_of_injective _ e.injective]
    congr 1; ext b
    simp only [Finset.mem_image, Finset.mem_filter, B']
    have hv_lt : v.val < 3 := v.isLt
    have hiff : ∀ b0 : ZMod 720,
        (w (e.symm b0)).val % 3 = (((v.val : ℕ) : ZMod (3 ^ (1 + 1))).val) % 3 ↔ b0.val % 3 = t.val := by
      intro b0
      have hv_rhs : (((v.val : ℕ) : ZMod (3 ^ (1 + 1))).val) % 3 = v.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : v.val < 3 ^ (1 + 1)), Nat.mod_eq_of_lt hv_lt]
      rw [hv_rhs]
      have hw_cast : ((w (e.symm b0)).val : ℕ) % 3 = (b0.val * invB 3 (1 + 1) 80) % 3 := by
        have hz_val : (modP (3 ^ (1 + 1)) 80 (e.symm b0)).val = b0.val % 9 := by
          have hcast : e.symm b0 = ((b0.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by simp [e]
          simp only [modP, hcast, map_natCast, ZMod.val_natCast]; norm_num
        simp only [w, ZMod.val_mul, hz_val, ZMod.val_natCast, show (3 : ℕ) ^ (1 + 1) = 9 by norm_num]
        rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), Nat.mul_mod,
          Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9),
          Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), ← Nat.mul_mod]
      have hmul3 : (invB 3 (1 + 1) 80 * 80) % 3 = 1 := by
        have := congrArg (· % 3) hinvB_cop
        simpa [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)] using this
      rw [hw_cast]
      have h80_mod : 80 % 3 = 2 := by norm_num
      have hinv_mod : invB 3 (1 + 1) 80 % 3 = 2 := by
        rw [Nat.mul_mod, h80_mod] at hmul3; omega
      rw [Nat.mul_mod, hinv_mod]
      dsimp [v]
      rw [Nat.mul_mod t.val 80 3, h80_mod]
      have ht_lt : t.val < 3 := t.isLt
      omega
    constructor
    · rintro ⟨b', ⟨⟨b0, hb0, rfl⟩, hmod⟩, rfl⟩
      exact ⟨hb0, (hiff b0).1 hmod⟩
    · rintro ⟨hb0, hmod⟩
      exact ⟨e.symm b, ⟨⟨b, hb0, rfl⟩, (hiff b).2 hmod⟩, e.apply_symm_apply b⟩
  rwa [hcB] at hr

/-- **Common `m_s` across the three children of a class modulo `3`.**
For a spectral pair `(A, B)` of size `3 * c` in `ℤ/(9 * b)` and a class `S` modulo `3`,
the integer `m` in `|U| * |B_v| = c * m + |A| * r` is the same for all three children `U ⊆ S`
modulo `9`. -/
theorem card_child_mul_card_eq_of_rowOrth_same_m {ι κ : Type*} [DecidableEq ι] {b c : ℕ} [NeZero b]
    {A : Finset ι} {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b}
    {z : ι → ZMod (3 ^ (1 + 1))} {w : κ → ZMod (3 ^ (1 + 1))}
    (hrow : RowOrth A B x y (1 + 1) z w) (hAB : A.card = B.card)
    (hA : A.card = 3 * c) (hc : c ≠ 0)
    (hsum_B : ∀ a ∈ A, ∀ a' ∈ A, z a = z a' →
      ∑ β ∈ B, cc x y a a' β = if a = a' then (A.card : ℂ) else 0)
    (s : ZMod (3 ^ (1 + 1))) :
    ∃ m : ℕ, ∀ u : Fin 3, ∀ v : Fin 3, ∃ r : ℕ,
      (cl A z 2 (child 2 s u.val)).card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card =
        c * m + A.card * r := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA0 : A.card ≠ 0 := hA ▸ Nat.mul_ne_zero (by norm_num) hc
  have hAC : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hA0
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
  set S := cl A z 1 s
  let U : Fin 3 → Finset ι := fun u => cl A z 2 (child 2 s u.val)
  have hUS : ∀ (u : Fin 3) (i : U u), (i : ι) ∈ S := fun u i => by
    have h1 := (mem_cl.1 i.2).2
    have hcm := child_mod (p := 3) (n := 1) (j := 2) (by norm_num) (by norm_num) s u.isLt
    have h2 := congrArg (· % 3 ^ 1) h1
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by norm_num : 1 ≤ 2))] at h2
    exact mem_cl.2 ⟨(mem_cl.1 i.2).1, h2.trans hcm⟩
  have hU_disj : ∀ {u u' : Fin 3}, u ≠ u' → ∀ {a a' : ι}, a ∈ U u → a' ∈ U u' →
      (z a).val % 3 ^ 2 ≠ (z a').val % 3 ^ 2 := by
    intro u u' hne a a' ha ha' heq
    have hc1 := (mem_cl.1 ha).2
    have hc2 := (mem_cl.1 ha').2
    have h1 := val_child (p := 3) (n := 1) (j := 2) (by norm_num) (by norm_num) s u.isLt
    have h2 := val_child (p := 3) (n := 1) (j := 2) (by norm_num) (by norm_num) s u'.isLt
    have hlt1 := child_lt (p := 3) (n := 1) (j := 2) (by norm_num) s u.isLt
    have hlt2 := child_lt (p := 3) (n := 1) (j := 2) (by norm_num) s u'.isLt
    rw [hc1, hc2, h1, h2, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
    exact hne (Fin.ext (by omega))
  -- Off-diagonal coupling matrix E on S
  let E : ι → ι → ℂ := fun i i' =>
    if (z i).val % 3 ^ 2 = (z i').val % 3 ^ 2 then 0 else (3 : ℂ)⁻¹ * Qj B x y w 0 0 i i'
  have hQ_eq_E : ∀ (u u' : Fin 3), u ≠ u' → ∀ v : Fin 3,
      ∀ i ∈ U u, ∀ i' ∈ U u', Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i i' = E i i' := by
    intro u u' hne v i hi i' hi'
    have hmod_ne := hU_disj hne hi hi'
    have hmod_eq : (z i).val % 3 ^ 1 = (z i').val % 3 ^ 1 :=
      (mem_cl.1 (hUS u ⟨i, hi⟩)).2.trans (mem_cl.1 (hUS u' ⟨i', hi'⟩)).2.symm
    have hmul := mul_Qj_eq_of_mod (p := 3) (n := 1) (j := 1) hrow (by norm_num) (by norm_num)
      (mem_cl.1 hi).1 (mem_cl.1 hi').1 hmod_eq hmod_ne ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))
    have hq0 : Qj B x y w 0 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i i' = Qj B x y w 0 0 i i' :=
      Qj_congr (by simp [Nat.mod_one]) i i'
    rw [hq0] at hmul
    simp only [E, ite_eq_right hmod_ne]
    field_simp [show (3 : ℂ) ≠ 0 by norm_num]
    linear_combination hmul
  -- Block matrices F u u' := E|_{U u × U u'}
  let F : (u u' : Fin 3) → Matrix (U u) (U u') ℂ := fun u u' => Matrix.of fun i i' => E i i'
  -- Key triple product identity: 3 • (F u u'' * F u'' u') = |A| • F u u' for distinct u, u', u''
  have hF_prod : ∀ u u' u'' : Fin 3, u ≠ u' → u ≠ u'' → u' ≠ u'' →
      (3 : ℂ) • (F u u'' * F u'' u') = (A.card : ℂ) • F u u' := by
    intro u u' u'' h12 h13 h23
    ext i i'
    simp only [Matrix.smul_apply, Matrix.mul_apply, F, Matrix.of_apply, smul_eq_mul]
    have hsum_v : ∀ v : Fin 3,
        ∑ l ∈ U u, Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l * E l i' +
        ∑ l ∈ U u', E i l * Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' +
        ∑ l ∈ U u'', E i l * E l i' = (A.card : ℂ) * E i i' := by
      intro v
      have hsq := sum_Qj_mul_Qj (x := x) (y := y) hrow hAB (Nat.sub_le (1 + 1) 1)
        ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) s (hUS u i) (hUS u' i')
      rw [show (1 + 1 - 1 : ℕ) = 1 by norm_num] at hsq
      have hsplit : ∑ l ∈ S, Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l *
            Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' =
          ∑ k : Fin 3, ∑ l ∈ U k, Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l *
            Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' := by
        dsimp only [U]
        rw [Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ cl A z 2 (child 2 s k),
          Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l *
            Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i') 3]
        exact (sum_child (B := A) (w := z) (j := 2) (n := 1) (p := 3) (by norm_num) (by norm_num) _ s).symm
      rw [hsplit] at hsq
      have huniv : (Finset.univ : Finset (Fin 3)) = {u, u', u''} := by
        clear * - h12 h13 h23
        ext k; fin_cases u <;> fin_cases u' <;> fin_cases u'' <;> fin_cases k <;> simp_all
      rw [huniv, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton] at hsq
      have hterm1 : ∑ l ∈ U u, Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l *
            Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' =
          ∑ l ∈ U u, Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l * E l i' :=
        Finset.sum_congr rfl fun l hl => by rw [hQ_eq_E u u' h12 v l hl i' i'.2]
      have hterm2 : ∑ l ∈ U u', Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l *
            Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' =
          ∑ l ∈ U u', E i l * Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' :=
        Finset.sum_congr rfl fun l hl => by rw [hQ_eq_E u u' h12 v i i.2 l hl]
      have hterm3 : ∑ l ∈ U u'', Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l *
            Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' =
          ∑ l ∈ U u'', E i l * E l i' :=
        Finset.sum_congr rfl fun l hl => by
          rw [hQ_eq_E u u'' h13 v i i.2 l hl, hQ_eq_E u'' u' h23.symm v l hl i' i'.2]
      rw [hterm1, hterm2, hterm3, hQ_eq_E u u' h12 v i i.2 i' i'.2] at hsq
      linear_combination hsq
    have hsum_all := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl fun v _ => hsum_v v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at hsum_all
    have hsum_Q : ∀ (a a' : ι), (z a).val % 3 ^ 2 = (z a').val % 3 ^ 2 → a ∈ A → a' ∈ A →
        ∑ v : Fin 3, Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) a a' =
          if a = a' then (A.card : ℂ) else 0 := by
      intro a a' hz_mod ha ha'
      have hz_eq : z a = z a' := by
        apply ZMod.val_injective
        rw [Nat.mod_eq_of_lt (z a).val_lt, Nat.mod_eq_of_lt (z a').val_lt] at hz_mod
        exact hz_mod
      have hsc := sum_child (B := B) (w := w) (j := 1) (n := 1) (p := 3) (by norm_num) (by norm_num) (cc x y a a') 0
      rw [Fin.sum_univ_eq_sum_range (fun v => Qj B x y w 1 ((v : ℕ) : ZMod (3 ^ (1 + 1))) a a') 3]
      have heq : ∑ v ∈ Finset.range 3, Qj B x y w 1 ((v : ℕ) : ZMod (3 ^ (1 + 1))) a a' =
          ∑ β ∈ B, cc x y a a' β := by
        have hch : ∀ v ∈ Finset.range 3, Qj B x y w 1 ((v : ℕ) : ZMod (3 ^ (1 + 1))) a a' =
            ∑ β ∈ cl B w 1 (child 1 0 v), cc x y a a' β := fun v hv => by
          have hv' := Finset.mem_range.1 hv
          simp [Qj, cl, child, Nat.mod_one, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega : v < 9), Nat.mod_eq_of_lt hv']
        rw [Finset.sum_congr rfl hch, hsc]
        simp [cl, Nat.mod_one]
      rw [heq, hsum_B a ha a' ha' hz_eq]
    have h1_sum : ∑ v : Fin 3, ∑ l ∈ U u, Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l * E l i' =
        (A.card : ℂ) * E i i' := by
      rw [Finset.sum_comm]
      have : ∀ l ∈ U u, ∑ v : Fin 3, Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) i l * E l i' =
          if (i : ι) = l then (A.card : ℂ) * E l i' else 0 := fun l hl => by
        rw [← Finset.sum_mul, hsum_Q i l ((mem_cl.1 i.2).2.trans (mem_cl.1 hl).2.symm)
          (mem_cl.1 i.2).1 (mem_cl.1 hl).1]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq (U u) (i : ι) (fun l => (A.card : ℂ) * E l i'),
        ite_eq_left i.2]
    have h2_sum : ∑ v : Fin 3, ∑ l ∈ U u', E i l * Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' =
        (A.card : ℂ) * E i i' := by
      rw [Finset.sum_comm]
      have : ∀ l ∈ U u', ∑ v : Fin 3, E i l * Qj B x y w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l i' =
          if l = (i' : ι) then E i l * (A.card : ℂ) else 0 := fun l hl => by
        rw [← Finset.mul_sum, hsum_Q l i' ((mem_cl.1 hl).2.trans (mem_cl.1 i'.2).2.symm)
          (mem_cl.1 hl).1 (mem_cl.1 i'.2).1]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (U u') (i' : ι) (fun l => E i l * (A.card : ℂ)),
        ite_eq_left i'.2, mul_comm]
    rw [h1_sum, h2_sum] at hsum_all
    rw [← Finset.sum_coe_sort (U u'')] at hsum_all
    linear_combination hsum_all
  -- Traces of F u u' * F u' u are all equal
  let T : Fin 3 → Fin 3 → ℂ := fun u u' => (F u u' * F u' u).trace
  have hT_eq : ∀ u u' u'' : Fin 3, u ≠ u' → u ≠ u'' → u' ≠ u'' → T u u' = T u'' u := by
    intro u u' u'' h12 h13 h23
    apply mul_left_cancel₀ hAC
    calc (A.card : ℂ) * T u u'
        = (((A.card : ℂ) • F u u') * F u' u).trace := by
          simp [T, Matrix.smul_mul, Matrix.trace_smul]
      _ = (((3 : ℂ) • (F u u'' * F u'' u')) * F u' u).trace := by
          rw [hF_prod u u' u'' h12 h13 h23]
      _ = ((3 : ℂ) • (F u u'' * (F u'' u' * F u' u))).trace := by
          simp [Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((3 : ℂ) • ((F u'' u' * F u' u) * F u u'')).trace := by
          rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm]
      _ = (((3 : ℂ) • (F u'' u' * F u' u)) * F u u'').trace := by
          simp [Matrix.smul_mul]
      _ = (((A.card : ℂ) • F u'' u) * F u u'').trace := by
          rw [hF_prod u'' u u' h13.symm h23.symm h12]
      _ = (A.card : ℂ) * T u'' u := by
          simp [T, Matrix.smul_mul, Matrix.trace_smul]
  have hT01_02 : T 0 1 = T 0 2 :=
    (hT_eq 0 1 2 (by simp) (by simp) (by simp)).trans (Matrix.trace_mul_comm _ _)
  have hT01_12 : T 0 1 = T 1 2 := by
    have h1 := hT_eq 1 0 2 (by simp) (by simp) (by simp)
    have h2 : T 0 1 = T 1 0 := Matrix.trace_mul_comm _ _
    have h3 : T 2 1 = T 1 2 := Matrix.trace_mul_comm _ _
    exact h2.trans (h1.trans h3)
  -- The trace of the common defect Z_u is independent of u
  have htr_EE : ∀ u : Fin 3,
      ∑ i : U u, ∑ l ∈ S, E i l * E l i = 2 * T 0 1 := by
    intro u
    have hsplit : ∀ i : U u, ∑ l ∈ S, E i l * E l i = ∑ k : Fin 3, ∑ l ∈ U k, E i l * E l i := by
      intro i
      dsimp only [U]
      rw [Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ cl A z 2 (child 2 s k), E i l * E l i) 3]
      exact (sum_child (B := A) (w := z) (j := 2) (n := 1) (p := 3) (by norm_num) (by norm_num) _ s).symm
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin 3, ∑ i : U u, ∑ l ∈ U k, E i l * E l i =
        if k = u then 0 else T u k := fun k => by
      by_cases hku : k = u
      · subst hku
        rw [ite_eq_left rfl]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l hl => ?_
        have hmod : (z i).val % 3 ^ 2 = (z l).val % 3 ^ 2 :=
          (mem_cl.1 i.2).2.trans (mem_cl.1 hl).2.symm
        simp only [E, ite_eq_left hmod, zero_mul]
      · rw [ite_eq_right hku]
        simp only [T, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, F, Matrix.of_apply]
        congr 1; ext i; exact (Finset.sum_coe_sort (U k) fun l => E i l * E l i).symm
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    fin_cases u
    · simp [Fin.sum_univ_three, ← hT01_02]; ring
    · simp [Fin.sum_univ_three, show T 1 0 = T 0 1 from Matrix.trace_mul_comm _ _, ← hT01_12]; ring
    · simp [Fin.sum_univ_three, show T 2 0 = T 0 2 from Matrix.trace_mul_comm _ _,
        show T 2 1 = T 1 2 from Matrix.trace_mul_comm _ _, ← hT01_02, ← hT01_12]; ring
  -- Apply ThreeProjections to each child u and identify m_u = (9/2) * tr(Z_u)
  have hm_of : ∀ u : Fin 3, ∃ m_u : ℕ,
      (m_u : ℝ) = (9 / 2 : ℝ) * (((A.card : ℂ) ^ 2)⁻¹ * (2 * T 0 1)).re ∧
      ∀ v : Fin 3, ∃ r : ℕ,
        (U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card = c * m_u + A.card * r := by
    intro u
    let f : U u → S := fun i => ⟨i, hUS u i⟩
    let D : Fin 3 → Matrix (U u) (U u) ℂ := fun v =>
      (block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).submatrix f f
    let Emat : Fin 3 → Matrix (U u) (U u) ℂ := fun v => ((A.card : ℂ)⁻¹) • D v
    have hsq : ∀ v : Fin 3, D v * D v = (block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) *
        block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).submatrix f f := fun v => by
      ext i i'
      rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      have hf : Function.Injective f := fun i i' h => Subtype.ext (congrArg (fun x : S => (x : ι)) h)
      refine (Finset.sum_image (s := Finset.univ) (g := f)
        (f := fun l => block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) (f i) l *
          block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) l (f i')) hf.injOn).symm.trans ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
      rw [show block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) (f i) l = 0 from ite_eq_right fun h => hl ?_,
        zero_mul]
      exact Finset.mem_image.2 ⟨⟨l, mem_cl.2 ⟨(mem_cl.1 l.2).1, h.symm.trans (mem_cl.1 i.2).2⟩⟩,
        Finset.mem_univ _, rfl⟩
    have hD_psd : ∀ v : Fin 3, (D v).PosSemidef := fun v => (posSemidef_block 1 S _).submatrix f
    have hE_H : ∀ v : Fin 3, (Emat v).IsHermitian := fun v => by
      dsimp [Emat]
      rw [Matrix.IsHermitian, conjTranspose_smul, (hD_psd v).isHermitian.eq]
      congr 1; simp
    have hE_psd : ∀ v : Fin 3, ∀ vec : U u → ℂ, 0 ≤ RCLike.re (star vec ⬝ᵥ (Emat v *ᵥ vec)) := by
      intro v vec
      dsimp [Emat]
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 : (A.card : ℂ)⁻¹ = (((A.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1]
      change 0 ≤ ((((A.card : ℝ)⁻¹ : ℝ) : ℂ) * (star vec ⬝ᵥ (D v *ᵥ vec))).re
      rw [Complex.re_ofReal_mul]
      have hDnn : 0 ≤ (star vec ⬝ᵥ (D v *ᵥ vec)).re :=
        (Complex.nonneg_iff.1 ((hD_psd v).dotProduct_mulVec_nonneg vec)).1
      exact mul_nonneg (inv_nonneg.2 hApos.le) hDnn
    let Z : Matrix (U u) (U u) ℂ := Emat 0 - Emat 0 * Emat 0
    have hE_Z : ∀ v : Fin 3, Emat v - Emat v * Emat v = Z := by
      intro v
      dsimp [Emat, Z]
      have hdiff := congrArg (Matrix.submatrix · f f)
        (card_smul_block_sub (p := 3) (n := 1) (j := 1) hrow hAB (by norm_num) (by norm_num) s
          (w₁ := ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))) (w₀ := ((0 : ℕ) : ZMod (3 ^ (1 + 1)))) (by simp [Nat.mod_one]))
      have hmod_eq : (A.card : ℂ) • D v - D v * D v = (A.card : ℂ) • D 0 - D 0 * D 0 := by
        rw [hsq v, hsq 0]; exact hdiff
      have hscale : ∀ w : Fin 3,
          (A.card : ℂ)⁻¹ • D w - ((A.card : ℂ)⁻¹ • D w) * ((A.card : ℂ)⁻¹ • D w) =
          ((A.card : ℂ) ^ 2)⁻¹ • ((A.card : ℂ) • D w - D w * D w) := fun w => by
        simp only [smul_mul_smul_comm, smul_sub, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [hAC]
      rw [hscale v, hscale 0, hmod_eq]
    have hE_sum : ∑ v : Fin 3, Emat v = 1 := by
      ext i i'
      simp only [Emat, D, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      have hmod_i : (z i).val % 3 ^ 2 = (z i').val % 3 ^ 2 :=
        (mem_cl.1 i.2).2.trans (mem_cl.1 i'.2).2.symm
      have hsum_v : ∑ v : Fin 3, block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) (f i) (f i') =
          ∑ β ∈ B, cc x y i i' β := by
        have hterm : ∀ v : Fin 3, block B x y z w 1 S ((v.val : ℕ) : ZMod (3 ^ (1 + 1))) (f i) (f i') =
            Qj B x y w 1 (child 1 0 v.val) i i' := fun v => by
          simp only [block, Matrix.of_apply, f, child, tsub_self, pow_zero, ZMod.val_zero,
            Nat.zero_mod, zero_add, one_mul]
          exact ite_eq_left hmod_i
        rw [Finset.sum_congr rfl fun v _ => hterm v, Fin.sum_univ_eq_sum_range (fun s => Qj B x y w 1 (child 1 0 s) i i') 3]
        have hsc := sum_child (B := B) (w := w) (j := 1) (n := 1) (p := 3) (by norm_num) (by norm_num) (cc x y i i') 0
        simpa [Qj, cl, Nat.mod_one] using hsc
      rw [hsum_v]
      have hz_eq : z i = z i' := by
        apply ZMod.val_injective
        rw [Nat.mod_eq_of_lt (z i).val_lt, Nat.mod_eq_of_lt (z i').val_lt] at hmod_i
        exact hmod_i
      rw [hsum_B i (mem_cl.1 i.2).1 i' (mem_cl.1 i'.2).1 hz_eq]
      by_cases hii : i = i'
      · subst hii; simp [hAC]
      · have hne : (i : ι) ≠ (i' : ι) := fun h => hii (Subtype.ext h)
        simp [hii, hne]
    -- Compute Z.trace = (|A|^2)⁻¹ * (2 * T 0 1)
    have hZ_tr : Z.trace = ((A.card : ℂ) ^ 2)⁻¹ * (2 * T 0 1) := by
      have hscale : Z = ((A.card : ℂ) ^ 2)⁻¹ • ((A.card : ℂ) • D 0 - D 0 * D 0) := by
        dsimp [Z, Emat]
        simp only [smul_mul_smul_comm, smul_sub, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [hAC]
      rw [hscale, Matrix.trace_smul, smul_eq_mul]
      congr 1
      have hdiag : ∀ i : U u, ((A.card : ℂ) • D 0 - D 0 * D 0) i i = ∑ l ∈ S, E i l * E l i := by
        intro i
        rw [Matrix.sub_apply, Matrix.smul_apply, hsq 0, Matrix.submatrix_apply, Matrix.mul_apply, smul_eq_mul]
        have hsq' := sum_Qj_mul_Qj (x := x) (y := y) hrow hAB (Nat.sub_le (1 + 1) 1)
          ((0 : ℕ) : ZMod (3 ^ (1 + 1))) s (hUS u i) (hUS u i)
        rw [show (1 + 1 - 1 : ℕ) = 1 by norm_num] at hsq'
        have hQ_split : ∀ l : S, Qj B x y w 1 ((0 : ℕ) : ZMod (3 ^ (1 + 1))) i l =
            block B x y z w 1 S ((0 : ℕ) : ZMod (3 ^ (1 + 1))) (f i) l + E i l := fun l => by
          simp only [block, E, Matrix.of_apply, f]
          split_ifs with hmod
          · simp
          · rw [zero_add]
            have hmod_eq : (z i).val % 3 ^ 1 = (z l).val % 3 ^ 1 :=
              (mem_cl.1 (hUS u i)).2.trans (mem_cl.1 l.2).2.symm
            have hmul := mul_Qj_eq_of_mod (p := 3) (n := 1) (j := 1) hrow (by norm_num) (by norm_num)
              (mem_cl.1 i.2).1 (mem_cl.1 l.2).1 hmod_eq hmod ((0 : ℕ) : ZMod (3 ^ (1 + 1)))
            have hq0 : Qj B x y w 0 ((0 : ℕ) : ZMod (3 ^ (1 + 1))) (i : ι) (l : ι) =
                Qj B x y w 0 0 (i : ι) (l : ι) :=
              Qj_congr (by simp [Nat.mod_one]) (i : ι) (l : ι)
            rw [hq0] at hmul
            field_simp [show (3 : ℂ) ≠ 0 by norm_num]; linear_combination hmul
        have hQ_split' : ∀ l : S, Qj B x y w 1 ((0 : ℕ) : ZMod (3 ^ (1 + 1))) l i =
            block B x y z w 1 S ((0 : ℕ) : ZMod (3 ^ (1 + 1))) l (f i) + E l i := fun l => by
          simp only [block, E, Matrix.of_apply, f]
          split_ifs with hmod
          · simp
          · rw [zero_add]
            have hmod_eq : (z l).val % 3 ^ 1 = (z i).val % 3 ^ 1 :=
              (mem_cl.1 l.2).2.trans (mem_cl.1 (hUS u i)).2.symm
            have hmul := mul_Qj_eq_of_mod (p := 3) (n := 1) (j := 1) hrow (by norm_num) (by norm_num)
              (mem_cl.1 l.2).1 (mem_cl.1 i.2).1 hmod_eq hmod ((0 : ℕ) : ZMod (3 ^ (1 + 1)))
            have hq0 : Qj B x y w 0 ((0 : ℕ) : ZMod (3 ^ (1 + 1))) (l : ι) (i : ι) =
                Qj B x y w 0 0 (l : ι) (i : ι) :=
              Qj_congr (by simp [Nat.mod_one]) (l : ι) (i : ι)
            rw [hq0] at hmul
            field_simp [show (3 : ℂ) ≠ 0 by norm_num]; linear_combination hmul
        rw [← Finset.sum_coe_sort S] at hsq' ⊢
        have hprod : ∑ l : S, Qj B x y w 1 ((0 : ℕ) : ZMod (3 ^ (1 + 1))) i l *
              Qj B x y w 1 ((0 : ℕ) : ZMod (3 ^ (1 + 1))) l i =
            ∑ l : S, (block B x y z w 1 S ((0 : ℕ) : ZMod (3 ^ (1 + 1))) (f i) l *
              block B x y z w 1 S ((0 : ℕ) : ZMod (3 ^ (1 + 1))) l (f i) + E i l * E l i) :=
          Finset.sum_congr rfl fun l _ => by
            rw [hQ_split l, hQ_split' l]
            simp only [block, E, f, Matrix.of_apply]
            split_ifs <;> simp_all
        rw [hprod, Finset.sum_add_distrib, hQ_split (f i), show E i (f i) = 0 by simp [E, f]] at hsq'
        simp only [D, Matrix.submatrix_apply, Fin.val_zero]
        linear_combination -hsq'
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_congr rfl fun i _ => hdiag i, htr_EE u]
    obtain ⟨m_u, hm_u, htr⟩ := Matrix.ThreeProjections.trace_eq_third_add_nat
      (by simp : Fintype.card (Fin 3) = 3) Emat Z hE_H hE_psd hE_Z hE_sum
    refine ⟨m_u, by rwa [hZ_tr] at hm_u, fun v => ?_⟩
    obtain ⟨r, hr⟩ := htr v
    refine ⟨r, ?_⟩
    have htr_D : (D v).trace.re = (((U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card : ℕ) : ℝ) := by
      have : (D v).trace = (((U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card : ℕ) : ℂ) := by
        simp [D, f, Matrix.trace, block, Qj_self]
      rw [this]; norm_cast
    have htr_E : (Emat v).trace.re = (A.card : ℝ)⁻¹ * (D v).trace.re := by
      dsimp [Emat]
      rw [Matrix.trace_smul, smul_eq_mul]
      have h1 : (A.card : ℂ)⁻¹ = (((A.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul]
    rw [htr_E, htr_D] at hr
    have hmul : (((U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card : ℕ) : ℝ) =
        (A.card : ℝ) * ((m_u : ℝ) / 3 + (r : ℝ)) := by
      field_simp [hApos.ne'] at hr ⊢; linarith
    have hcast : (((U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card : ℕ) : ℝ) =
        ((c * m_u + A.card * r : ℕ) : ℝ) := by
      rw [hmul, hA]; push_cast; ring
    exact_mod_cast hcast
  obtain ⟨m, hm_val, hm0⟩ := hm_of 0
  refine ⟨m, fun u v => ?_⟩
  obtain ⟨m_u, hmu_val, hmu⟩ := hm_of u
  have heq_m : m_u = m := by
    exact_mod_cast hmu_val.trans hm_val.symm
  rw [← heq_m]
  exact hmu v

/-- **Class-size equation for 60 onsets on `720 = 9 * 80` pulses with common `m_s`.**
For any spectral pair `(A, B)` of size `60` in `ℤ/720` and any residue `s` modulo `3`,
there exists a single `m : ℕ` such that for all three children `s + 3 * u` modulo `9`
and all three classes `t` modulo `3`, `|A_{s+3u}| * |B_t| = 20 * m + 60 * r` for some `r : ℕ`. -/
theorem card_child_mul_card_eq_720_same_m {A B : Finset (ZMod 720)}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = 60) (s : Fin 3) :
    ∃ m : ℕ, ∀ u t : Fin 3, ∃ r : ℕ,
      (A.filter fun a => a.val % 9 = s.val + 3 * u.val).card *
        (B.filter fun b => b.val % 3 = t.val).card = 20 * m + 60 * r := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero 80 := ⟨by norm_num⟩
  have hcop : Nat.Coprime 3 80 := by norm_num
  have hAB : A.card = B.card := h.card_eq
  let e : ZMod (3 ^ (1 + 1) * 80) ≃+* ZMod 720 := ZMod.ringEquivCongr (by norm_num)
  let A' : Finset (ZMod (3 ^ (1 + 1) * 80)) := A.image e.symm
  let B' : Finset (ZMod (3 ^ (1 + 1) * 80)) := B.image e.symm
  let x : ZMod (3 ^ (1 + 1) * 80) → ZMod 80 := modB (3 ^ (1 + 1)) 80
  let y : ZMod (3 ^ (1 + 1) * 80) → ZMod 80 := fun β =>
    modB (3 ^ (1 + 1)) 80 β * (invP (3 ^ (1 + 1)) 80 : ZMod 80)
  let z : ZMod (3 ^ (1 + 1) * 80) → ZMod (3 ^ (1 + 1)) := modP (3 ^ (1 + 1)) 80
  let w : ZMod (3 ^ (1 + 1) * 80) → ZMod (3 ^ (1 + 1)) := fun β =>
    modP (3 ^ (1 + 1)) 80 β * (invB 3 (1 + 1) 80 : ZMod (3 ^ (1 + 1)))
  have hA'card : A'.card = A.card := Finset.card_image_of_injective _ e.symm.injective
  have hB'card : B'.card = B.card := Finset.card_image_of_injective _ e.symm.injective
  have hAB' : A'.card = B'.card := by rw [hA'card, hB'card, hAB]
  have hrow : RowOrth A' B' x y (1 + 1) z w :=
    rowOrth_coords hcop fun a ha a' ha' hne => by
      have ha0 : e a ∈ A := by obtain ⟨a0, h0, rfl⟩ := Finset.mem_image.1 ha; simpa using h0
      have ha'0 : e a' ∈ A := by obtain ⟨a0, h0, rfl⟩ := Finset.mem_image.1 ha'; simpa using h0
      have hne0 : e a ≠ e a' := fun heq => hne (e.injective heq)
      have h0 := h.symm.sum_stdAddChar_sub_eq_zero ha0 ha'0 hne0
      change ∑ t ∈ B.image e.symm, stdAddChar (t * (a - a')) = 0
      rw [Finset.sum_image e.symm.injective.injOn]
      simpa [e, map_sub, mul_comm] using h0
  have hsum_B : ∀ a ∈ A', ∀ a' ∈ A', z a = z a' →
      ∑ β ∈ B', cc x y a a' β = if a = a' then (A'.card : ℂ) else 0 := by
    intro a ha a' ha' hz
    by_cases haa : a = a'
    · subst haa; simp [cc, hAB']
    · simp only [ite_eq_right haa]
      have h0 : ∑ β ∈ B', stdAddChar ((a - a') * β) = 0 := by
        have ha0 : e a ∈ A := by obtain ⟨a0, h0, rfl⟩ := Finset.mem_image.1 ha; simpa using h0
        have ha'0 : e a' ∈ A := by obtain ⟨a0, h0, rfl⟩ := Finset.mem_image.1 ha'; simpa using h0
        have hne0 : e a ≠ e a' := fun heq => haa (e.injective heq)
        have hsp := h.symm.sum_stdAddChar_sub_eq_zero ha0 ha'0 hne0
        change ∑ β ∈ B.image e.symm, stdAddChar ((a - a') * β) = 0
        rw [Finset.sum_image e.symm.injective.injOn]
        simpa [e, map_sub, mul_comm] using hsp
      have hterm : ∀ β ∈ B', cc x y a a' β = stdAddChar ((a - a') * β) := fun β _ => by
        have hcrt := stdAddChar_eq_mul (p := 3) (e := 1 + 1) (b := 80) hcop ((a - a') * β)
        simp only [map_mul, map_sub] at hcrt
        rw [hcrt, show modP (3 ^ (1 + 1)) 80 a = modP (3 ^ (1 + 1)) 80 a' from hz]
        simp [cc, x, y, mul_assoc]
      rw [Finset.sum_congr rfl hterm]; exact h0
  obtain ⟨m, hm⟩ := card_child_mul_card_eq_of_rowOrth_same_m hrow hAB' (c := 20)
    (by rw [hA'card, hA]) (by norm_num) hsum_B ((s.val : ℕ) : ZMod (3 ^ (1 + 1)))
  have hinvB_cop : (invB 3 (1 + 1) 80 * 80) % 9 = 1 := by
    have h1 : ((80 : ZMod (3 ^ (1 + 1))) * (80 : ZMod (3 ^ (1 + 1)))⁻¹) = 1 :=
      ZMod.coe_mul_inv_eq_one 80 (by norm_num)
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_mul, show (80 : ZMod (3 ^ (1 + 1))).val = 8 by decide,
      show (1 : ZMod (3 ^ (1 + 1))).val = 1 by decide] at h2
    have h3 : (invB 3 (1 + 1) 80 * 80) % 9 = (8 * invB 3 (1 + 1) 80) % 9 := by omega
    rw [h3]; simpa [invB] using h2
  refine ⟨m, fun u t => ?_⟩
  let v : Fin 3 := ⟨(t.val * 80) % 3, Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨r, hr⟩ := hm u v
  refine ⟨r, ?_⟩
  have hcA : (cl A' z 2 (child 2 ((s.val : ℕ) : ZMod (3 ^ (1 + 1))) u.val)).card =
      (A.filter fun a => a.val % 9 = s.val + 3 * u.val).card := by
    rw [cl, ← Finset.card_image_of_injective _ e.injective]
    congr 1; ext a
    simp only [Finset.mem_image, Finset.mem_filter, A']
    have hs_lt : s.val < 3 := s.isLt
    have hu_lt : u.val < 3 := u.isLt
    have hch_val : (child 2 ((s.val : ℕ) : ZMod (3 ^ (1 + 1))) u.val).val % 3 ^ 2 = s.val + 3 * u.val := by
      have h1 := val_child (p := 3) (n := 1) (j := 2) (by norm_num) (by norm_num)
        ((s.val : ℕ) : ZMod (3 ^ (1 + 1))) hu_lt
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : s.val < 3 ^ (1 + 1)),
        Nat.mod_eq_of_lt (by omega : s.val < 3 ^ 1)]
      norm_num; omega
    have hiff : ∀ a0 : ZMod 720,
        (z (e.symm a0)).val % 3 ^ 2 = (child 2 ((s.val : ℕ) : ZMod (3 ^ (1 + 1))) u.val).val % 3 ^ 2 ↔
          a0.val % 9 = s.val + 3 * u.val := fun a0 => by
      have hz_val : (z (e.symm a0)).val = a0.val % 9 := by
        have hcast : e.symm a0 = ((a0.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by simp [e]
        simp only [z, modP, hcast, map_natCast, ZMod.val_natCast]; norm_num
      rw [hz_val, hch_val, show (3 : ℕ) ^ 2 = 9 by norm_num, Nat.mod_mod]
    constructor
    · rintro ⟨a', ⟨⟨a0, ha0, rfl⟩, hmod⟩, rfl⟩; exact ⟨ha0, (hiff a0).1 hmod⟩
    · rintro ⟨ha0, hmod⟩; exact ⟨e.symm a, ⟨⟨a, ha0, rfl⟩, (hiff a).2 hmod⟩, e.apply_symm_apply a⟩
  have hcB : (cl B' w 1 ((v.val : ℕ) : ZMod (3 ^ (1 + 1)))).card =
      (B.filter fun b => b.val % 3 = t.val).card := by
    rw [cl, ← Finset.card_image_of_injective _ e.injective]
    congr 1; ext b
    simp only [Finset.mem_image, Finset.mem_filter, B']
    have hv_lt : v.val < 3 := v.isLt
    have hiff : ∀ b0 : ZMod 720,
        (w (e.symm b0)).val % 3 = (((v.val : ℕ) : ZMod (3 ^ (1 + 1))).val) % 3 ↔ b0.val % 3 = t.val := by
      intro b0
      have hv_rhs : (((v.val : ℕ) : ZMod (3 ^ (1 + 1))).val) % 3 = v.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : v.val < 3 ^ (1 + 1)), Nat.mod_eq_of_lt hv_lt]
      rw [hv_rhs]
      have hw_cast : ((w (e.symm b0)).val : ℕ) % 3 = (b0.val * invB 3 (1 + 1) 80) % 3 := by
        have hz_val : (modP (3 ^ (1 + 1)) 80 (e.symm b0)).val = b0.val % 9 := by
          have hcast : e.symm b0 = ((b0.val : ℕ) : ZMod (3 ^ (1 + 1) * 80)) := by simp [e]
          simp only [modP, hcast, map_natCast, ZMod.val_natCast]; norm_num
        simp only [w, ZMod.val_mul, hz_val, ZMod.val_natCast, show (3 : ℕ) ^ (1 + 1) = 9 by norm_num]
        rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), Nat.mul_mod,
          Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9),
          Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9), ← Nat.mul_mod]
      have hmul3 : (invB 3 (1 + 1) 80 * 80) % 3 = 1 := by
        have := congrArg (· % 3) hinvB_cop
        simpa [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)] using this
      rw [hw_cast]
      have h80_mod : 80 % 3 = 2 := by norm_num
      have hinv_mod : invB 3 (1 + 1) 80 % 3 = 2 := by
        rw [Nat.mul_mod, h80_mod] at hmul3; omega
      rw [Nat.mul_mod, hinv_mod]
      dsimp [v]
      rw [Nat.mul_mod t.val 80 3, h80_mod]
      have ht_lt : t.val < 3 := t.isLt
      omega
    constructor
    · rintro ⟨b', ⟨⟨b0, hb0, rfl⟩, hmod⟩, rfl⟩; exact ⟨hb0, (hiff b0).1 hmod⟩
    · rintro ⟨hb0, hmod⟩; exact ⟨e.symm b, ⟨⟨b, hb0, rfl⟩, (hiff b).2 hmod⟩, e.apply_symm_apply b⟩
  rwa [hA'card, hA, hcA, hcB] at hr

end TilingCanons
