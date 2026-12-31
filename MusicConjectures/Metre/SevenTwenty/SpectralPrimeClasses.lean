module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLinks
public import MusicConjectures.Metre.SevenTwenty.KProjections

/-!
# Class-size equation for `p`-adic children (every odd prime `p`) via `KProjections`

Generalizes `SpectralSevenTwentyClasses` from `p = 3` (`720 = 9 * 80`) to **every odd prime `p`**
on `ℤ/(p² * b)` (`p ∤ b`): for a spectral pair `(A, B)` of size `p * c` (`c ≠ 0`) and any residue
`u` modulo `p²`, there exists `m : ℕ` such that for every residue `v : Fin p` modulo `p`, there is
`r : ℕ` with

`|A_{u mod p²}| * |B_{v mod p}| = c * m + |A| * r`.

In particular:
* `720 = 9 * 80`, `|A| = 60` (`p = 3, c = 20`): `|A_{u}| * |B_{v}| = 20 * m + 60 * r`.
* `1008 = 9 * 112`, `|A| = 84` (`p = 3, c = 28`): `|A_{u}| * |B_{v}| = 28 * m + 84 * r`.
* `1200 = 25 * 48`, `|A| = 60` (`p = 5, c = 12`): `|A_{u}| * |B_{v}| = 12 * m + 60 * r`.
-/

@[expose] public section

namespace TilingCanons

open ZMod Matrix UnusedPrime UnusedPrimePow LevelMatching Digits

open scoped ComplexOrder

/-- **Class-size equation for any odd prime `p` (modulus `p² * b`).**
For a spectral pair `(A, B)` of size `p * c` in `ℤ/(p² * b)` (`p` odd prime, `c ≠ 0`) and a
class `U = cl A z 2 u` modulo `p²`, there exists `m : ℕ` such that for every `v : Fin p`, there is
`r : ℕ` with `|U| * |B_{v mod p}| = c * m + |A| * r`. -/
theorem card_child_mul_card_eq_of_rowOrth_prime {ι κ : Type*} [DecidableEq ι]
    {p b c : ℕ} [Fact p.Prime] [NeZero b] (hp3 : 3 ≤ p)
    {A : Finset ι} {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b}
    {z : ι → ZMod (p ^ (1 + 1))} {w : κ → ZMod (p ^ (1 + 1))}
    (hrow : RowOrth A B x y (1 + 1) z w) (hAB : A.card = B.card)
    (hA : A.card = p * c) (hc : c ≠ 0)
    (hsum_B : ∀ a ∈ A, ∀ a' ∈ A, z a = z a' →
      ∑ β ∈ B, cc x y a a' β = if a = a' then (A.card : ℂ) else 0)
    (u : ZMod (p ^ (1 + 1))) :
    ∃ m : ℕ, ∀ v : Fin p, ∃ r : ℕ,
      (cl A z 2 u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (1 + 1)))).card =
        c * m + A.card * r := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  have hA0 : A.card ≠ 0 := hA ▸ Nat.mul_ne_zero hp0.ne' hc
  have hAC : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hA0
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
  set S := cl A z 1 u
  set U := cl A z 2 u
  have hUS : ∀ i : U, (i : ι) ∈ S := fun i => by
    have h1 := congrArg (· % p ^ 1) (mem_cl.1 i.2).2
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by norm_num : 1 ≤ 2))] at h1
    exact mem_cl.2 ⟨(mem_cl.1 i.2).1, h1⟩
  let f : U → S := fun i => ⟨i, hUS i⟩
  let D : Fin p → Matrix U U ℂ := fun v =>
    (block B x y z w 1 S ((v.val : ℕ) : ZMod (p ^ (1 + 1)))).submatrix f f
  let E : Fin p → Matrix U U ℂ := fun v => ((A.card : ℂ)⁻¹) • D v
  have hsq : ∀ v : Fin p, D v * D v = (block B x y z w 1 S ((v.val : ℕ) : ZMod (p ^ (1 + 1))) *
      block B x y z w 1 S ((v.val : ℕ) : ZMod (p ^ (1 + 1)))).submatrix f f := fun v => by
    ext i i'
    rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    have hf : Function.Injective f := fun i i' h => Subtype.ext (congrArg (fun u : S => (u : ι)) h)
    refine (Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun l => block B x y z w 1 S ((v.val : ℕ) : ZMod (p ^ (1 + 1))) (f i) l *
        block B x y z w 1 S ((v.val : ℕ) : ZMod (p ^ (1 + 1))) l (f i')) hf.injOn).symm.trans ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    rw [show block B x y z w 1 S ((v.val : ℕ) : ZMod (p ^ (1 + 1))) (f i) l = 0 from ite_eq_right fun h => hl ?_,
      zero_mul]
    exact Finset.mem_image.2 ⟨⟨l, mem_cl.2 ⟨(mem_cl.1 l.2).1, h.symm.trans (mem_cl.1 i.2).2⟩⟩,
      Finset.mem_univ _, rfl⟩
  have hD_psd : ∀ v : Fin p, (D v).PosSemidef := fun v => (posSemidef_block 1 S _).submatrix f
  have hE_H : ∀ v : Fin p, (E v).IsHermitian := fun v => by
    dsimp [E]
    rw [Matrix.IsHermitian, conjTranspose_smul, (hD_psd v).isHermitian.eq]
    congr 1; simp
  have hE_psd : ∀ v : Fin p, ∀ vec : U → ℂ, 0 ≤ RCLike.re (star vec ⬝ᵥ (E v *ᵥ vec)) := by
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
  let v0 : Fin p := ⟨0, hp0⟩
  let Z : Matrix U U ℂ := E v0 - E v0 * E v0
  have hE_Z : ∀ v : Fin p, E v - E v * E v = Z := by
    intro v
    dsimp [E, Z]
    have hdiff := congrArg (Matrix.submatrix · f f)
      (card_smul_block_sub (p := p) (n := 1) (j := 1) hrow hAB (by norm_num) (by norm_num) u
        (w₁ := ((v.val : ℕ) : ZMod (p ^ (1 + 1)))) (w₀ := ((0 : ℕ) : ZMod (p ^ (1 + 1)))) (by simp [Nat.mod_one]))
    have hmod_eq : (A.card : ℂ) • D v - D v * D v = (A.card : ℂ) • D v0 - D v0 * D v0 := by
      rw [hsq v, hsq v0]
      exact hdiff
    have hscale : ∀ w' : Fin p,
        (A.card : ℂ)⁻¹ • D w' - ((A.card : ℂ)⁻¹ • D w') * ((A.card : ℂ)⁻¹ • D w') =
        ((A.card : ℂ) ^ 2)⁻¹ • ((A.card : ℂ) • D w' - D w' * D w') := fun w' => by
      simp only [smul_mul_smul_comm, smul_sub, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [hAC]
    rw [hscale v, hscale v0, hmod_eq]
  have hE_sum : ∑ v : Fin p, E v = 1 := by
    ext i i'
    simp only [E, D, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    have hmod_i : (z i).val % p ^ 2 = (z i').val % p ^ 2 :=
      (mem_cl.1 i.2).2.trans (mem_cl.1 i'.2).2.symm
    have hsum_v : ∑ v : Fin p, block B x y z w 1 S ((v.val : ℕ) : ZMod (p ^ (1 + 1))) (f i) (f i') =
        ∑ β ∈ B, cc x y i i' β := by
      have hterm : ∀ v : Fin p, block B x y z w 1 S ((v.val : ℕ) : ZMod (p ^ (1 + 1))) (f i) (f i') =
          Qj B x y w 1 (child 1 0 v.val) i i' := fun v => by
        simp only [block, Matrix.of_apply, f, child, tsub_self, pow_zero, ZMod.val_zero,
          Nat.zero_mod, zero_add, one_mul]
        exact ite_eq_left hmod_i
      rw [Finset.sum_congr rfl fun v _ => hterm v,
        Fin.sum_univ_eq_sum_range (fun s => Qj B x y w 1 (child 1 0 s) i i') p]
      have hsc := sum_child (B := B) (w := w) (j := 1) (n := 1) (p := p) (by norm_num) (by norm_num) (cc x y i i') 0
      simpa [Qj, cl, Nat.mod_one] using hsc
    rw [hsum_v]
    have hz_eq : z i = z i' := by
      apply ZMod.val_injective
      rw [Nat.mod_eq_of_lt (z i).val_lt, Nat.mod_eq_of_lt (z i').val_lt] at hmod_i
      exact hmod_i
    rw [hsum_B i (mem_cl.1 i.2).1 i' (mem_cl.1 i'.2).1 hz_eq]
    by_cases heq : i = i'
    · subst heq; simp [hAC]
    · have hne : (i : ι) ≠ (i' : ι) := fun h => heq (Subtype.ext h)
      simp [heq, hne]
  obtain ⟨m, -, hm⟩ := Matrix.KProjections.trace_eq_div_add_nat (τ := Fin p) (by simpa using hp3)
    E Z hE_H hE_psd hE_Z hE_sum
  refine ⟨m, fun v => ?_⟩
  obtain ⟨r, hr⟩ := hm v
  refine ⟨r, ?_⟩
  have htr_D : (D v).trace.re = (((cl A z 2 u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (1 + 1)))).card : ℕ) : ℝ) := by
    have : (D v).trace = (((cl A z 2 u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (1 + 1)))).card : ℕ) : ℂ) := by
      simp [D, f, Matrix.trace, block, Qj_self]
      exact Or.inl rfl
    rw [this]; norm_cast
  have htr_E : (E v).trace.re = (A.card : ℝ)⁻¹ * (D v).trace.re := by
    dsimp [E]
    rw [Matrix.trace_smul, smul_eq_mul]
    have h1 : (A.card : ℂ)⁻¹ = (((A.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
  rw [htr_E, htr_D] at hr
  have hmul : (((cl A z 2 u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (1 + 1)))).card : ℕ) : ℝ) =
      (A.card : ℝ) * ((m : ℝ) / (p : ℝ) + (r : ℝ)) := by
    rw [Fintype.card_fin] at hr
    field_simp [hApos.ne'] at hr ⊢; linarith
  have hcast : (((cl A z 2 u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (1 + 1)))).card : ℕ) : ℝ) =
      ((c * m + A.card * r : ℕ) : ℝ) := by
    rw [hmul, hA]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
    push_cast; field_simp [hpR]
  exact_mod_cast hcast

end TilingCanons
