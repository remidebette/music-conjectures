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

end TilingCanons
