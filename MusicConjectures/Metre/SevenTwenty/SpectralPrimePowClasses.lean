module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralLinks
public import MusicConjectures.Metre.SevenTwenty.KProjections

/-!
# Class-size equation for `p`-adic children at arbitrary depth `p^(n+1)`

Generalizes `SpectralPrimeClasses` from `p^2` (`n = 1`) to **every prime power `p^(n+1)`**
(`p` odd prime, `n : ℕ`) on `ℤ/(p^(n+1) * b)` (`p ∤ b`): for a spectral pair `(A, B)` of size
`p * c` (`c ≠ 0`) and any residue `s` modulo `p^n`, there is a single `m : ℕ` (common to all `p`
children of `s` modulo `p^(n+1)`) such that for every `u, v : Fin p`, there is `r : ℕ` with

`|A_{child (n+1) s u}| * |B_{v mod p}| = c * m + |A| * r`,

and if `m = 0`, any two rows of `A` in `cl A z n s` that lie in distinct classes modulo `p^(n+1)`
are orthogonal at level `0`.

Applies directly to `1080@90`, `1512@126`, `2160@{60,75,90,180}`, `2376@198`,
`2700@{60,75,90,225}` (`p = 3, n = 2`), and `1620@45`, `2268@63` (`p = 3, n = 3`).
-/

@[expose] public section

namespace TilingCanons

open ZMod Matrix UnusedPrime UnusedPrimePow LevelMatching Digits

open scoped ComplexOrder

/-- **Common `m_s` across all `p` children at arbitrary `p`-adic depth `p^(n+1)`.**
For a spectral pair `(A, B)` of size `p * c` (`p ≥ 3` prime, `c ≠ 0`) and a class
`S = cl A z n s` modulo `p^n`, there is a single `m : ℕ` such that for all `u, v : Fin p`,
there exists `r : ℕ` with `|A_{child (n+1) s u}| * |B_{v mod p}| = c * m + |A| * r`.
If `m = 0`, any two rows of `S` in distinct classes modulo `p^(n+1)` are orthogonal at level `0`. -/
theorem card_child_mul_card_eq_of_rowOrth_prime_pow {ι κ : Type*} [DecidableEq ι]
    {p b c n : ℕ} [Fact p.Prime] [NeZero b] (hp3 : 3 ≤ p)
    {A : Finset ι} {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b}
    {z : ι → ZMod (p ^ (n + 1))} {w : κ → ZMod (p ^ (n + 1))}
    (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (hA : A.card = p * c) (hc : c ≠ 0)
    (hsum_B : ∀ a ∈ A, ∀ a' ∈ A, z a = z a' →
      ∑ β ∈ B, cc x y a a' β = if a = a' then (A.card : ℂ) else 0)
    (s : ZMod (p ^ (n + 1))) :
    ∃ m : ℕ, (m = 0 → ∀ i ∈ cl A z n s, ∀ l ∈ cl A z n s,
        (z i).val % p ^ (n + 1) ≠ (z l).val % p ^ (n + 1) → Qj B x y w 0 0 i l = 0) ∧
      ∀ u v : Fin p, ∃ r : ℕ,
        (cl A z (n + 1) (child (n + 1) s u.val)).card *
          (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1)))).card =
            c * m + A.card * r := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp0.ne'
  have hp1C : (p : ℂ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hA0 : A.card ≠ 0 := hA ▸ Nat.mul_ne_zero hp0.ne' hc
  have hAC : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hA0
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
  set S := cl A z n s
  let U : Fin p → Finset ι := fun u => cl A z (n + 1) (child (n + 1) s u.val)
  let grp : S → Fin p := fun i => ⟨(z i).val / p ^ n % p, Nat.mod_lt _ hp0⟩
  have hpow_succ : p ^ (n + 1) = p ^ n * p := pow_succ p n
  have hgrp_iff : ∀ i i' : S, grp i = grp i' ↔
      (z i).val % p ^ (n + 1) = (z i').val % p ^ (n + 1) := by
    intro i i'
    have hlow : (z i).val % p ^ n = (z i').val % p ^ n :=
      (mem_cl.1 i.2).2.trans (mem_cl.1 i'.2).2.symm
    have hmod_i : (z i).val % p ^ (n + 1) = (z i).val := Nat.mod_eq_of_lt (z i).val_lt
    have hmod_i' : (z i').val % p ^ (n + 1) = (z i').val := Nat.mod_eq_of_lt (z i').val_lt
    have hdiv_i : (z i).val / p ^ n < p := Nat.div_lt_of_lt_mul (by rw [← hpow_succ]; exact (z i).val_lt)
    have hdiv_i' : (z i').val / p ^ n < p := Nat.div_lt_of_lt_mul (by rw [← hpow_succ]; exact (z i').val_lt)
    rw [hmod_i, hmod_i']
    constructor
    · intro hg
      have hq : (z i).val / p ^ n = (z i').val / p ^ n := by
        have := congrArg Fin.val hg
        dsimp [grp] at this
        rwa [Nat.mod_eq_of_lt hdiv_i, Nat.mod_eq_of_lt hdiv_i'] at this
      have h1 := Nat.div_add_mod (z i).val (p ^ n)
      have h2 := Nat.div_add_mod (z i').val (p ^ n)
      rw [← h1, ← h2, hq, hlow]
    · intro hz
      exact Fin.ext (by simp [grp, hz])
  have hmem_U : ∀ i : S, (i : ι) ∈ U (grp i) := fun i => by
    have hlow : (z i).val % p ^ n = s.val % p ^ n := (mem_cl.1 i.2).2
    have hch := val_child (p := p) (n := n) (j := n + 1) (by omega) le_rfl s (grp i).isLt
    have hlt := child_lt (p := p) (n := n) (j := n + 1) (by omega) s (grp i).isLt
    have hdiv_lt : (z i).val / p ^ n < p :=
      Nat.div_lt_of_lt_mul (by rw [← hpow_succ]; exact (z i).val_lt)
    have hval : (child (n + 1) s (grp i).val).val = (z i).val := by
      rw [hch, show (n + 1 - 1 : ℕ) = n from by omega, ← hlow]
      dsimp [grp]
      rw [Nat.mod_eq_of_lt hdiv_lt, Nat.mod_add_div]
    exact mem_cl.2 ⟨(mem_cl.1 i.2).1, by rw [hval]⟩
  have hUS : ∀ (u : Fin p) (i : U u), (i : ι) ∈ S := fun u i => by
    have h1 := (mem_cl.1 i.2).2
    have hcm := child_mod (p := p) (n := n) (j := n + 1) (by omega) le_rfl s u.isLt
    have h2 := congrArg (· % p ^ n) h1
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ n))] at h2
    exact mem_cl.2 ⟨(mem_cl.1 i.2).1, h2.trans (by simpa using hcm)⟩
  have hgrp_of_U : ∀ (u : Fin p) (i : U u), grp ⟨i, hUS u i⟩ = u := fun u i => by
    have h1 := (mem_cl.1 i.2).2
    have hch := val_child (p := p) (n := n) (j := n + 1) (by omega) le_rfl s u.isLt
    have hlt := child_lt (p := p) (n := n) (j := n + 1) (by omega) s u.isLt
    rw [hch, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (z i).val_lt] at h1
    have hpn_pos : 0 < p ^ n := pow_pos hp0 n
    have hs_lt : s.val % p ^ n < p ^ n := Nat.mod_lt _ hpn_pos
    have hdiv : (z i).val / p ^ n = u.val := by
      rw [h1, show (n + 1 - 1 : ℕ) = n from by omega, mul_comm,
        Nat.add_mul_div_right _ _ hpn_pos, Nat.div_eq_of_lt hs_lt, zero_add]
    exact Fin.ext (by simp [grp, hdiv, Nat.mod_eq_of_lt u.isLt])
  -- Scaled off-diagonal coupling matrix `H` and block-diagonal matrices `D v` on `S`.
  let H : Matrix S S ℂ := Matrix.of fun i i' =>
    if grp i = grp i' then 0 else ((A.card : ℂ)⁻¹) * ((p : ℂ)⁻¹) * Qj B x y w 0 0 i i'
  let Qmat : Fin p → Matrix S S ℂ := fun v =>
    ((A.card : ℂ)⁻¹) • Matrix.of fun (i i' : S) =>
      Qj B x y w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1))) (i : ι) (i' : ι)
  let D : Fin p → Matrix S S ℂ := fun v =>
    Matrix.of fun i i' => if grp i = grp i' then Qmat v i i' else 0
  have hQ_eq : ∀ v : Fin p, Qmat v = D v + H := fun v => by
    ext i i'
    simp only [Matrix.add_apply, D, H, Matrix.of_apply]
    by_cases hg : grp i = grp i'
    · rw [ite_eq_left hg, ite_eq_left hg, add_zero]
    · rw [ite_eq_right hg, ite_eq_right hg, zero_add]
      have hmod_ne : (z i).val % p ^ (n + 1) ≠ (z i').val % p ^ (n + 1) :=
        fun h => hg ((hgrp_iff i i').2 h)
      have hmod_eq : (z i).val % p ^ n = (z i').val % p ^ n :=
        (mem_cl.1 i.2).2.trans (mem_cl.1 i'.2).2.symm
      have hmul := mul_Qj_eq_of_mod (p := p) (n := n) (j := 1) hrow le_rfl (by omega)
        (mem_cl.1 i.2).1 (mem_cl.1 i'.2).1
        (by simpa [show n + 1 - 1 = n by omega] using hmod_eq)
        (by simpa [show n + 1 - 1 + 1 = n + 1 by omega] using hmod_ne)
        ((v.val : ℕ) : ZMod (p ^ (n + 1)))
      have hq0 : Qj B x y w 0 ((v.val : ℕ) : ZMod (p ^ (n + 1))) (i : ι) (i' : ι) =
          Qj B x y w 0 0 (i : ι) (i' : ι) :=
        Qj_congr (by simp only [pow_zero, Nat.mod_one]) (i : ι) (i' : ι)
      rw [hq0] at hmul
      simp only [Qmat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      field_simp [hpC, hAC]
      linear_combination hmul
  have hH_H : H.IsHermitian := by
    ext i i'
    simp only [Matrix.conjTranspose_apply, H, Matrix.of_apply]
    by_cases hg : grp i' = grp i
    · rw [ite_eq_left hg, ite_eq_left hg.symm, star_zero]
    · rw [ite_eq_right hg, ite_eq_right (Ne.symm hg)]
      change starRingEnd ℂ ((A.card : ℂ)⁻¹ * (p : ℂ)⁻¹ * Qj B x y w 0 0 i' i) = _
      rw [map_mul, map_mul, conj_Qj, map_inv₀, map_inv₀, map_natCast, map_natCast]
  have hQ_H : ∀ v : Fin p, (Qmat v).IsHermitian := fun v => by
    ext i i'
    simp only [Matrix.conjTranspose_apply, Qmat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    change starRingEnd ℂ ((A.card : ℂ)⁻¹ * Qj B x y w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1))) i' i) = _
    rw [map_mul, conj_Qj, map_inv₀, map_natCast]
  have hD_H : ∀ v : Fin p, (D v).IsHermitian := fun v => by
    ext i i'
    simp only [Matrix.conjTranspose_apply, D, Matrix.of_apply]
    by_cases hg : grp i' = grp i
    · rw [ite_eq_left hg, ite_eq_left hg.symm]; exact congrFun (congrFun (hQ_H v).eq i) i'
    · rw [ite_eq_right hg, ite_eq_right (Ne.symm hg), star_zero]
  have hQ2 : ∀ v : Fin p, Qmat v * Qmat v = Qmat v := fun v => by
    ext i i'
    simp only [Qmat, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hsq := sum_Qj_mul_Qj (x := x) (y := y) hrow hAB (Nat.le_succ n)
      ((v.val : ℕ) : ZMod (p ^ (n + 1))) s i.2 i'.2
    rw [show (n + 1 - n : ℕ) = 1 by omega] at hsq
    have hlhs : ∑ l : S, ((A.card : ℂ)⁻¹ * Qj B x y w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1))) i l) *
        ((A.card : ℂ)⁻¹ * Qj B x y w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1))) l i') =
        (A.card : ℂ)⁻¹ * (A.card : ℂ)⁻¹ * ∑ l ∈ S,
          Qj B x y w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1))) i l *
          Qj B x y w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1))) l i' := by
      rw [← Finset.sum_coe_sort S, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hlhs, hsq]
    field_simp [hAC]
  have hD_sum : ∑ v : Fin p, D v = 1 := by
    ext i i'
    simp only [Matrix.sum_apply, D, Matrix.of_apply, Matrix.one_apply]
    by_cases hg : grp i = grp i'
    · rw [Finset.sum_congr rfl fun v _ => ite_eq_left hg]
      have hz_mod : (z i).val % p ^ (n + 1) = (z i').val % p ^ (n + 1) := (hgrp_iff i i').1 hg
      have hz_eq : z i = z i' := by
        apply ZMod.val_injective
        rw [Nat.mod_eq_of_lt (z i).val_lt, Nat.mod_eq_of_lt (z i').val_lt] at hz_mod
        exact hz_mod
      have hsum_v : ∑ v : Fin p, Qj B x y w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1))) i i' =
          ∑ β ∈ B, cc x y i i' β := by
        have hterm : ∀ v : Fin p, Qj B x y w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1))) i i' =
            Qj B x y w 1 (child 1 0 v.val) i i' := fun v => by
          simp only [child, tsub_self, pow_zero, ZMod.val_zero, Nat.zero_mod, zero_add, one_mul]
        rw [Finset.sum_congr rfl fun v _ => hterm v,
          Fin.sum_univ_eq_sum_range (fun t => Qj B x y w 1 (child 1 0 t) i i') p]
        have hsc := sum_child (B := B) (w := w) (j := 1) (n := n) (p := p) le_rfl (by omega)
          (cc x y i i') 0
        simpa [Qj, cl, Nat.mod_one] using hsc
      simp only [Qmat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum, hsum_v,
        hsum_B i (mem_cl.1 i.2).1 i' (mem_cl.1 i'.2).1 hz_eq]
      by_cases he : i = i'
      · subst he; simp [hAC]
      · have hne : (i : ι) ≠ (i' : ι) := fun h => he (Subtype.ext h); simp [he, hne]
    · rw [Finset.sum_congr rfl fun v _ => ite_eq_right hg, Finset.sum_const_zero]
      have hne : i ≠ i' := fun h => hg (by rw [h])
      rw [ite_eq_right hne]
  have hD_psd : ∀ v : Fin p, ∀ vec : S → ℂ, 0 ≤ RCLike.re (star vec ⬝ᵥ (D v *ᵥ vec)) := by
    intro v vec
    have hQpsd : (Qmat v).PosSemidef := by
      have h1 : Qmat v = (Qmat v)ᴴ * Qmat v := by rw [(hQ_H v).eq, hQ2 v]
      rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hsplit : star vec ⬝ᵥ (D v *ᵥ vec) =
        ∑ u : Fin p, star (fun i => if grp i = u then vec i else 0) ⬝ᵥ
          (Qmat v *ᵥ (fun i => if grp i = u then vec i else 0)) := by
      calc star vec ⬝ᵥ (D v *ᵥ vec)
          = ∑ i : S, star (vec i) * ∑ j : S, D v i j * vec j := by simp [dotProduct, mulVec]
        _ = ∑ u : Fin p, ∑ i : S, (if grp i = u then star (vec i) else 0) *
              ∑ j : S, Qmat v i j * (if grp j = u then vec j else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            have : ∀ u : Fin p, (if grp i = u then star (vec i) else 0) *
                  ∑ j : S, Qmat v i j * (if grp j = u then vec j else 0) =
                if grp i = u then star (vec i) * ∑ j : S, D v i j * vec j else 0 := fun u => by
              split_ifs with hu
              · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
                simp only [D, Matrix.of_apply]
                by_cases hj : grp j = u
                · rw [ite_eq_left (hu.trans hj.symm), ite_eq_left hj]
                · rw [ite_eq_right hj, mul_zero,
                    ite_eq_right (fun h : grp i = grp j => hj (h.symm.trans hu)), zero_mul]
              · simp
            rw [Finset.sum_congr rfl fun u _ => this u,
              Finset.sum_ite_eq Finset.univ (grp i) (fun _ => star (vec i) * ∑ j : S, D v i j * vec j),
              ite_eq_left (Finset.mem_univ _)]
        _ = ∑ u : Fin p, star (fun i => if grp i = u then vec i else 0) ⬝ᵥ
              (Qmat v *ᵥ (fun i => if grp i = u then vec i else 0)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [dotProduct, mulVec, Pi.star_apply, apply_ite star, star_zero]
    rw [hsplit, map_sum]
    exact Finset.sum_nonneg fun u _ => (Complex.nonneg_iff.1 (hQpsd.dotProduct_mulVec_nonneg _)).1
  let Z : Matrix S S ℂ := Matrix.of fun i i' => if grp i = grp i' then (H * H) i i' else 0
  have hDZ : ∀ v : Fin p, D v - D v * D v = Z := fun v => by
    have hsq := hQ2 v
    rw [hQ_eq v, add_mul, mul_add, mul_add] at hsq
    ext i i'
    have hij := congrFun (congrFun hsq i) i'
    simp only [Matrix.sub_apply, Matrix.add_apply, Z, Matrix.of_apply] at hij ⊢
    by_cases hg : grp i = grp i'
    · rw [ite_eq_left hg]
      have hDH0 : (D v * H) i i' = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ => ?_
        simp only [D, H, Matrix.of_apply]
        by_cases hj : grp i = grp j
        · rw [ite_eq_left hj, ite_eq_left (hj.symm.trans hg), mul_zero]
        · rw [ite_eq_right hj, zero_mul]
      have hHD0 : (H * D v) i i' = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ => ?_
        simp only [D, H, Matrix.of_apply]
        by_cases hj : grp j = grp i'
        · rw [ite_eq_left hj, ite_eq_left (hg.trans hj.symm), zero_mul]
        · rw [ite_eq_right hj, mul_zero]
      have hH0 : H i i' = 0 := by simp [H, hg]
      rw [hDH0, hHD0, hH0] at hij
      linear_combination -hij
    · rw [ite_eq_right hg]
      have hD0 : D v i i' = 0 := by simp [D, hg]
      have hDD0 : (D v * D v) i i' = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ => ?_
        simp only [D, Matrix.of_apply]
        by_cases hj : grp i = grp j
        · rw [ite_eq_left hj, ite_eq_right (fun h => hg (hj.trans h)), mul_zero]
        · rw [ite_eq_right hj, zero_mul]
      rw [hD0, hDD0, sub_self]
  have hH2_off : ∀ i i' : S, grp i ≠ grp i' →
      (H * H) i i' = (((p : ℂ) - 2) / (p : ℂ)) * H i i' := fun i i' hg => by
    have hsum_v : ∑ v : Fin p, ((D v * H) i i' + (H * D v) i i' + (H * H) i i') =
        ∑ _v : Fin p, H i i' := Finset.sum_congr rfl fun v _ => by
      have hsq := hQ2 v
      rw [hQ_eq v, add_mul, mul_add, mul_add] at hsq
      have hij := congrFun (congrFun hsq i) i'
      simp only [Matrix.add_apply] at hij
      have hD0 : D v i i' = 0 := by simp [D, hg]
      have hDD0 : (D v * D v) i i' = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ => ?_
        simp only [D, Matrix.of_apply]
        by_cases hj : grp i = grp j
        · rw [ite_eq_right (fun h => hg (hj.trans h)), mul_zero]
        · rw [ite_eq_right hj, zero_mul]
      rw [hD0, hDD0] at hij; linear_combination hij
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_v
    have h1 : ∑ v : Fin p, (D v * H) i i' = H i i' := by
      rw [← Matrix.sum_apply, ← Finset.sum_mul, hD_sum, Matrix.one_mul]
    have h2 : ∑ v : Fin p, (H * D v) i i' = H i i' := by
      rw [← Matrix.sum_apply, ← Finset.mul_sum, hD_sum, Matrix.mul_one]
    rw [h1, h2] at hsum_v
    field_simp [hpC]; linear_combination hsum_v
  let cV : ℂ := (p : ℂ) ^ 2 / ((p : ℂ) - 1)
  let PV : Matrix S S ℂ := cV • Z
  have hZH : Z.IsHermitian := by
    have hHH : (H * H).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, hH_H.eq]
    ext i i'
    simp only [Matrix.conjTranspose_apply, Z, Matrix.of_apply]
    by_cases hg : grp i' = grp i
    · rw [ite_eq_left hg, ite_eq_left hg.symm]; exact congrFun (congrFun hHH.eq i) i'
    · rw [ite_eq_right hg, ite_eq_right (Ne.symm hg), star_zero]
  have hPV_H : PV.IsHermitian := by
    dsimp [PV]; rw [Matrix.IsHermitian, conjTranspose_smul, hZH.eq]
    congr 1; dsimp [cV]; simp
  have hPV2 : PV * PV = PV := by
    let v0 : Fin p := ⟨0, hp0⟩
    have hspec := (hD_H v0).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    set U0 : Matrix S S ℂ := ((hD_H v0).eigenvectorUnitary : Matrix S S ℂ)
    set lam : S → ℝ := (hD_H v0).eigenvalues
    have hZ_diag : Z = U0 * diagonal (RCLike.ofReal ∘ fun i => lam i - (lam i) ^ 2) * star U0 := by
      rw [← hDZ v0, hspec]
      calc U0 * diagonal (RCLike.ofReal ∘ lam) * star U0 -
            (U0 * diagonal (RCLike.ofReal ∘ lam) * star U0) *
            (U0 * diagonal (RCLike.ofReal ∘ lam) * star U0)
          = U0 * (diagonal (RCLike.ofReal ∘ lam) -
              diagonal (RCLike.ofReal ∘ lam) * diagonal (RCLike.ofReal ∘ lam)) * star U0 := by
            have hmul : (U0 * diagonal (RCLike.ofReal ∘ lam) * star U0) *
                (U0 * diagonal (RCLike.ofReal ∘ lam) * star U0) =
                U0 * (diagonal (RCLike.ofReal ∘ lam) * diagonal (RCLike.ofReal ∘ lam)) * star U0 := by
              have hU0 : star U0 * U0 = 1 := Unitary.coe_star_mul_self _
              calc (U0 * diagonal (RCLike.ofReal ∘ lam) * star U0) *
                    (U0 * diagonal (RCLike.ofReal ∘ lam) * star U0)
                  = U0 * (diagonal (RCLike.ofReal ∘ lam) * ((star U0 * U0) *
                      diagonal (RCLike.ofReal ∘ lam))) * star U0 := by
                    simp only [Matrix.mul_assoc]
                _ = U0 * (diagonal (RCLike.ofReal ∘ lam) * diagonal (RCLike.ofReal ∘ lam)) * star U0 := by
                    rw [hU0, Matrix.one_mul]
            rw [hmul, mul_sub, sub_mul]
        _ = U0 * diagonal (RCLike.ofReal ∘ fun i => lam i - (lam i) ^ 2) * star U0 := by
            rw [diagonal_mul_diagonal]
            congr 2; ext i j
            simp only [Matrix.sub_apply, Matrix.diagonal_apply, Function.comp_apply]
            split_ifs <;> simp [sq]
    have hPV_diag : PV = U0 * diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) * star U0 := by
      dsimp [PV]
      calc cV • Z
          = cV • (U0 * diagonal (RCLike.ofReal ∘ fun i => lam i - (lam i) ^ 2) * star U0) := by rw [hZ_diag]
        _ = cV • (U0 * diagonal (RCLike.ofReal ∘ fun i => lam i - (lam i) ^ 2)) * star U0 :=
            (Matrix.smul_mul _ _ _).symm
        _ = U0 * (cV • diagonal (RCLike.ofReal ∘ fun i => lam i - (lam i) ^ 2)) * star U0 := by
            rw [Matrix.mul_smul]
        _ = U0 * diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) * star U0 := by
            congr 2; ext i j
            simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Function.comp_apply]
            split_ifs <;> simp
    rw [hPV_diag]
    calc U0 * diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) * star U0 *
          (U0 * diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) * star U0)
        = U0 * (diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) *
            diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ))) * star U0 := by
          have hU0 : star U0 * U0 = 1 := Unitary.coe_star_mul_self _
          calc (U0 * diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) * star U0) *
                (U0 * diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) * star U0)
              = U0 * (diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) * ((star U0 * U0) *
                  diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)))) * star U0 := by
                simp only [Matrix.mul_assoc]
            _ = U0 * (diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) *
                  diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ))) * star U0 := by
                rw [hU0, Matrix.one_mul]
      _ = U0 * diagonal (fun i => cV * ((lam i - (lam i) ^ 2 : ℝ) : ℂ)) * star U0 := by
          rw [diagonal_mul_diagonal]; congr 2; ext i j
          simp only [Matrix.diagonal_apply]; split_ifs with hij
          · rcases Matrix.KProjections.eigenvalues_mem (τ := Fin p) (by simpa using hp3)
              D Z hD_H hD_psd hDZ hD_sum v0 i with h | h | h
            · simp [lam, h]
            · rw [Fintype.card_fin] at h
              simp only [lam, h, cV]; push_cast; field_simp [hpC, hp1C]
            · simp [lam, h]
          · simp
  have hHPV : H * PV = H := by
    have hzero : ∀ vec : S → ℂ, H *ᵥ ((1 - PV) *ᵥ vec) = 0 := fun vec => by
      set y := (1 - PV) *ᵥ vec
      have hZy : Z *ᵥ y = 0 := by
        have : PV *ᵥ y = 0 := by
          dsimp [y]; rw [mulVec_mulVec, mul_sub, Matrix.mul_one, hPV2, sub_self, zero_mulVec]
        dsimp [PV] at this; rw [smul_mulVec] at this
        have hcV : cV ≠ 0 := div_ne_zero (pow_ne_zero 2 hpC) hp1C
        exact (smul_eq_zero.1 this).resolve_left hcV
      have hnorm : ∑ u : Fin p, ∑ i : S, ‖(H *ᵥ (fun j => if grp j = u then y j else 0)) i‖ ^ 2 = 0 := by
        have hterm : ∀ u : Fin p,
            RCLike.re (star (fun j => if grp j = u then y j else 0) ⬝ᵥ
              (Z *ᵥ (fun j => if grp j = u then y j else 0))) =
            ∑ i : S, ‖(H *ᵥ (fun j => if grp j = u then y j else 0)) i‖ ^ 2 := fun u => by
          set yu : S → ℂ := fun j => if grp j = u then y j else 0
          have h1 : star yu ⬝ᵥ (Z *ᵥ yu) = star yu ⬝ᵥ ((H * H) *ᵥ yu) := by
            simp only [dotProduct, mulVec, Z, Matrix.of_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : grp i = u
            · congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : grp j = u
              · rw [ite_eq_left (hi.trans hj.symm)]
              · simp [yu, hj]
            · simp [yu, hi]
          rw [h1, ← mulVec_mulVec]
          have hst : star yu ⬝ᵥ (H *ᵥ (H *ᵥ yu)) = star (H *ᵥ yu) ⬝ᵥ (H *ᵥ yu) := by
            rw [Matrix.star_mulVec, hH_H.eq, Matrix.dotProduct_mulVec]
          rw [hst]
          simp only [dotProduct, Pi.star_apply]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := Complex.mul_conj ((H *ᵥ yu) i)
          rw [mul_comm] at h; rw [Complex.star_def, h, Complex.normSq_eq_norm_sq]
          exact Complex.ofReal_re _
        rw [Finset.sum_congr rfl fun u _ => (hterm u).symm]
        have hsum_Z : ∑ u : Fin p, star (fun j => if grp j = u then y j else 0) ⬝ᵥ
              (Z *ᵥ (fun j => if grp j = u then y j else 0)) = star y ⬝ᵥ (Z *ᵥ y) := by
          simp only [dotProduct, mulVec, Z, Matrix.of_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : ∀ u : Fin p, star (if grp i = u then y i else 0) *
                ∑ j : S, (if grp i = grp j then (H * H) i j else 0) * (if grp j = u then y j else 0) =
              if grp i = u then star (y i) * ∑ j : S, (if grp i = grp j then (H * H) i j else 0) * y j else 0 := fun u => by
            split_ifs with hu
            · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : grp j = u
              · rw [ite_eq_left hj]
              · rw [ite_eq_right hj, ite_eq_right (fun h => hj (h.symm.trans hu)), zero_mul, zero_mul]
            · simp
          dsimp only [Pi.star_apply]
          rw [Finset.sum_congr rfl fun u _ => this u,
            Finset.sum_ite_eq Finset.univ (grp i), ite_eq_left (Finset.mem_univ _)]
        have hre : ∑ u : Fin p, RCLike.re (star (fun j => if grp j = u then y j else 0) ⬝ᵥ
              (Z *ᵥ (fun j => if grp j = u then y j else 0))) = RCLike.re (star y ⬝ᵥ (Z *ᵥ y)) := by
          rw [← map_sum, hsum_Z]
        rw [hre, hZy, dotProduct_zero, map_zero]
      have hHy_u : ∀ u : Fin p, H *ᵥ (fun j => if grp j = u then y j else 0) = 0 := fun u => by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
          Finset.sum_nonneg fun i _ => sq_nonneg _).1 hnorm u (Finset.mem_univ u)
        ext i
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i)
        simpa using h2
      have hsum_y : y = ∑ u : Fin p, (fun j => if grp j = u then y j else 0) := by
        ext j; simp
      conv_lhs => rw [hsum_y]
      ext i
      have hsum_i : (H *ᵥ (∑ u : Fin p, fun j => if grp j = u then y j else 0)) i =
          ∑ u : Fin p, (H *ᵥ (fun j => if grp j = u then y j else 0)) i := by
        simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_i]; simp [hHy_u]
    ext i j
    have h := congrFun (hzero (Pi.single j 1)) i
    rw [mulVec_mulVec, mulVec_single, MulOpposite.op_one, one_smul, Pi.zero_apply,
      mul_sub, Matrix.mul_one] at h
    simp only [Matrix.col_apply, Matrix.sub_apply, sub_eq_zero] at h
    exact h.symm
  have hPVH : PV * H = H := by
    have := congrArg Matrix.conjTranspose hHPV
    rw [conjTranspose_mul, hPV_H.eq, hH_H.eq] at this
    exact this
  let R : Matrix S S ℂ := H + ((p : ℂ)⁻¹) • PV
  have hRH : R.IsHermitian := by
    dsimp [R]; rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, hH_H.eq, hPV_H.eq]
    congr 2; simp
  have hH2_eq : H * H = (((p : ℂ) - 2) / (p : ℂ)) • H + (((p : ℂ) - 1) / (p : ℂ) ^ 2) • PV := by
    ext i i'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, PV, Z, Matrix.of_apply]
    by_cases hg : grp i = grp i'
    · rw [ite_eq_left hg, show H i i' = 0 by simp [H, hg], mul_zero, zero_add]
      dsimp [cV]; field_simp [hpC, hp1C]
    · rw [ite_eq_right hg, mul_zero, mul_zero, add_zero]
      exact hH2_off i i' hg
  have hR2 : R * R = R := by
    dsimp [R]
    calc (H + ((p : ℂ)⁻¹) • PV) * (H + ((p : ℂ)⁻¹) • PV)
        = H * H + ((p : ℂ)⁻¹) • (H * PV) + ((p : ℂ)⁻¹) • (PV * H) +
            ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) • (PV * PV) := by
          rw [add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_mul_smul_comm]
          abel
      _ = ((((p : ℂ) - 2) / (p : ℂ)) • H + (((p : ℂ) - 1) / (p : ℂ) ^ 2) • PV) +
            ((p : ℂ)⁻¹) • H + ((p : ℂ)⁻¹) • H + ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) • PV := by
          rw [hH2_eq, hHPV, hPVH, hPV2]
      _ = H + ((p : ℂ)⁻¹) • PV := by
          ext i i'
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp [hpC]; ring
  let Pblk : Fin p → Matrix S S ℂ := fun u =>
    Matrix.of fun i i' => if grp i = u ∧ grp i' = u then PV i i' else 0
  have hPblk_H : ∀ u : Fin p, (Pblk u).IsHermitian := fun u => by
    ext i i'; simp only [Matrix.conjTranspose_apply, Pblk, Matrix.of_apply]
    by_cases h : grp i' = u ∧ grp i = u
    · rw [ite_eq_left h, ite_eq_left h.symm]; exact congrFun (congrFun hPV_H.eq i) i'
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), star_zero]
  have hPblk_2 : ∀ u : Fin p, Pblk u * Pblk u = Pblk u := fun u => by
    ext i i'
    simp only [Matrix.mul_apply, Pblk, Matrix.of_apply]
    by_cases hi : grp i = u ∧ grp i' = u
    · rw [ite_eq_left hi]
      have hsq := congrFun (congrFun hPV2 i) i'
      rw [Matrix.mul_apply] at hsq
      rw [← hsq]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : grp j = u
      · rw [ite_eq_left ⟨hi.1, hj⟩, ite_eq_left ⟨hj, hi.2⟩]
      · rw [ite_eq_right (fun h => hj h.2), zero_mul]
        have : PV i j = 0 := by simp [PV, Z, hi.1, Ne.symm hj]
        rw [this, zero_mul]
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h1 h2
      · exact absurd ⟨h1.1, h2.2⟩ hi
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  have hPblk_supp : ∀ u i i', (grp i ≠ u ∨ grp i' ≠ u) → Pblk u i i' = 0 := fun u i i' h => by
    simp only [Pblk, Matrix.of_apply]; refine ite_eq_right ?_; rintro ⟨h1, h2⟩; rcases h with h | h <;> exact h (by assumption)
  have hRdiag : ∀ u i i', grp i = u → grp i' = u → R i i' = ((Fintype.card (Fin p) : ℂ)⁻¹) * Pblk u i i' :=
    fun u i i' h1 h2 => by
      simp only [R, H, Pblk, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Fintype.card_fin]
      rw [ite_eq_left (h1.trans h2.symm), ite_eq_left (And.intro h1 h2), zero_add]
  have heq_tr := Matrix.KProjections.equal_trace_of_block_projection (τ := Fin p) (by simpa using hp0)
    grp R Pblk hRH hR2 hPblk_H hPblk_2 hPblk_supp hRdiag
  have hm_of : ∀ u : Fin p, ∃ m_u : ℕ, (m_u : ℝ) = (Pblk u).trace.re ∧
      ∀ v : Fin p, ∃ r : ℕ,
        (U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1)))).card = c * m_u + A.card * r := fun u => by
    let Du : Fin p → Matrix (U u) (U u) ℂ := fun v =>
      Matrix.of fun i i' => D v ⟨i, hUS u i⟩ ⟨i', hUS u i'⟩
    let Zu : Matrix (U u) (U u) ℂ := Matrix.of fun i i' => Z ⟨i, hUS u i⟩ ⟨i', hUS u i'⟩
    have hDu_H : ∀ v : Fin p, (Du v).IsHermitian := fun v => by
      ext i i'; exact congrFun (congrFun (hD_H v).eq ⟨i, hUS u i⟩) ⟨i', hUS u i'⟩
    have hDu_psd : ∀ v : Fin p, ∀ vec : U u → ℂ, 0 ≤ RCLike.re (star vec ⬝ᵥ (Du v *ᵥ vec)) := fun v vec => by
      let extVec : S → ℂ := fun i => if hi : (i : ι) ∈ U u then vec ⟨i, hi⟩ else 0
      have h1 := hD_psd v extVec
      have heq : star extVec ⬝ᵥ (D v *ᵥ extVec) = star vec ⬝ᵥ (Du v *ᵥ vec) := by
        let fU : U u → S := fun i => ⟨i, hUS u i⟩
        have hfU : Function.Injective fU := fun a b h => Subtype.ext (congrArg (fun s : S => (s : ι)) h)
        have houter : ∀ g : S → ℂ, (∀ s : S, (s : ι) ∉ U u → g s = 0) →
            ∑ s : S, g s = ∑ i : U u, g (fU i) := fun g hg =>
          ((Finset.sum_subset (Finset.subset_univ (Finset.univ.image fU)) fun s _ hs =>
            hg s fun hsu => hs (Finset.mem_image.2 ⟨⟨s, hsu⟩, Finset.mem_univ _, rfl⟩)).symm).trans
            (Finset.sum_image fun _ _ _ _ h => hfU h)
        simp only [dotProduct, mulVec, Du, Matrix.of_apply, extVec]
        rw [houter _ fun s hs => by simp [hs]]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.star_apply, fU, dite_eq_left i.2]; congr 1
        rw [houter _ fun s hs => by simp [hs]]
        exact Finset.sum_congr rfl fun j _ => by simp [fU, j.2]
      rwa [heq] at h1
    have hDu_Z : ∀ v : Fin p, Du v - Du v * Du v = Zu := fun v => by
      let fU : U u → S := fun i => ⟨i, hUS u i⟩
      have hfU : Function.Injective fU := fun a b h => Subtype.ext (congrArg (fun s : S => (s : ι)) h)
      ext i i'
      have h := congrFun (congrFun (hDZ v) (fU i)) (fU i')
      simp only [Matrix.sub_apply, Matrix.mul_apply, Du, Zu, Matrix.of_apply] at h ⊢
      rw [← h]; congr 1
      symm
      refine ((Finset.sum_subset (Finset.subset_univ (Finset.univ.image fU)) fun s _ hs => ?_).symm).trans
        (Finset.sum_image fun _ _ _ _ he => hfU he)
      have hne : grp (fU i) ≠ grp s := fun hgs => hs <|
        Finset.mem_image.2 ⟨⟨s, (by rw [hgrp_of_U u i] at hgs; exact hgs ▸ hmem_U s)⟩, Finset.mem_univ _, rfl⟩
      simp [D, hne]
    have hDu_sum : ∑ v : Fin p, Du v = 1 := by
      ext i i'
      have h := congrFun (congrFun hD_sum ⟨i, hUS u i⟩) ⟨i', hUS u i'⟩
      simp only [Matrix.sum_apply, Du, Matrix.of_apply, Matrix.one_apply] at h ⊢
      by_cases he : i = i'
      · subst he; simpa using h
      · have hne : (⟨i, hUS u i⟩ : S) ≠ ⟨i', hUS u i'⟩ :=
          fun hh => he (Subtype.ext (congrArg (fun s : S => (s : ι)) hh))
        simpa [he, hne] using h
    obtain ⟨m_u, hmu, htr⟩ := Matrix.KProjections.trace_eq_div_add_nat (τ := Fin p) (by simpa using hp3)
      Du Zu hDu_H hDu_psd hDu_Z hDu_sum
    have hPblk_tr : (Pblk u).trace.re = ((p : ℝ) ^ 2 / ((p : ℝ) - 1)) * Zu.trace.re := by
      have h1 : (Pblk u).trace = cV * Zu.trace := by
        let fU : U u → S := fun i => ⟨i, hUS u i⟩
        have hfU : Function.Injective fU := fun a b h => Subtype.ext (congrArg (fun s : S => (s : ι)) h)
        simp only [Matrix.trace, Matrix.diag_apply, Pblk, PV, Zu, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fU)) fun s _ hs => by
          have hne : grp s ≠ u := fun hgu => hs <|
            Finset.mem_image.2 ⟨⟨s, hgu ▸ hmem_U s⟩, Finset.mem_univ _, rfl⟩
          simp [hne]]
        rw [Finset.sum_image fun _ _ _ _ he => hfU he]
        exact Finset.sum_congr rfl fun i _ => by simp [fU, hgrp_of_U u i]
      rw [h1]
      have hcVR : cV = (((p : ℝ) ^ 2 / ((p : ℝ) - 1) : ℝ) : ℂ) := by dsimp [cV]; push_cast; rfl
      rw [hcVR, Complex.re_ofReal_mul]
    refine ⟨m_u, by rw [hPblk_tr]; simpa [Fintype.card_fin] using hmu, fun v => ?_⟩
    obtain ⟨r, hr⟩ := htr v
    refine ⟨r, ?_⟩
    have htr_Du : (Du v).trace.re =
        ((U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1)))).card : ℝ) / (A.card : ℝ) := by
      have : (Du v).trace =
          ((A.card : ℂ)⁻¹) * (((U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1)))).card : ℕ) : ℂ) := by
        simp [Du, D, Qmat, Matrix.trace, Qj_self]
        ring
      rw [this]
      have h1 : ((A.card : ℂ)⁻¹) = (((A.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul]; simp [div_eq_inv_mul]
    rw [htr_Du, Fintype.card_fin] at hr
    have hcast : (((U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1)))).card : ℕ) : ℝ) =
        ((c * m_u + A.card * r : ℕ) : ℝ) := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
      have hmul : (((U u).card * (cl B w 1 ((v.val : ℕ) : ZMod (p ^ (n + 1)))).card : ℕ) : ℝ) =
          (A.card : ℝ) * ((m_u : ℝ) / (p : ℝ) + (r : ℝ)) := by
        have := congrArg (· * (A.card : ℝ)) hr
        field_simp [hApos.ne', hpR] at this ⊢
        push_cast at this ⊢
        linarith
      rw [hmul, hA]; push_cast; field_simp [hpR]
    exact_mod_cast hcast
  let u0 : Fin p := ⟨0, hp0⟩
  obtain ⟨m, hm_val, _⟩ := hm_of u0
  refine ⟨m, fun hm_zero i hi l hl hil => ?_, fun u v => ?_⟩
  · have hZ_tr_zero : Z.trace.re = 0 := by
      have hPV_tr : PV.trace.re = 0 := by
        have hc : PV.trace = ∑ u : Fin p, (Pblk u).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Pblk, Matrix.of_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hterm : ∀ u : Fin p, (if grp j = u ∧ grp j = u then PV j j else 0) =
              if grp j = u then PV j j else 0 := fun u => by simp
          rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_ite_eq Finset.univ (grp j),
            ite_eq_left (Finset.mem_univ _)]
        rw [hc, Complex.re_sum]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [heq_tr u, ← heq_tr u0, ← hm_val, hm_zero, Nat.cast_zero]
      have hcVR : cV = (((p : ℝ) ^ 2 / ((p : ℝ) - 1) : ℝ) : ℂ) := by dsimp [cV]; push_cast; rfl
      have htr : PV.trace.re = ((p : ℝ) ^ 2 / ((p : ℝ) - 1)) * Z.trace.re := by
        dsimp [PV]; rw [Matrix.trace_smul, smul_eq_mul, hcVR, Complex.re_ofReal_mul]
      rw [htr] at hPV_tr
      have hcpos : (0 : ℝ) < (p : ℝ) ^ 2 / ((p : ℝ) - 1) := by
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      exact (mul_eq_zero.1 hPV_tr).resolve_left hcpos.ne'
    have hZ_re : Z.trace.re = ∑ a : S, ∑ b : S, ‖H a b‖ ^ 2 := by
      have hdiag : ∀ a : S, (Z a a).re = ∑ b : S, ‖H a b‖ ^ 2 := fun a => by
        have h1 : Z a a = ∑ b : S, H a b * star (H a b) := by
          simp only [Z, Matrix.of_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1; exact (congrFun (congrFun hH_H.eq b) a).symm
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        exact Complex.ofReal_re _
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ => hdiag a
    rw [hZ_re] at hZ_tr_zero
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).1 hZ_tr_zero ⟨i, hi⟩ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 h1 ⟨l, hl⟩ (Finset.mem_univ _)
    have hH0 : H ⟨i, hi⟩ ⟨l, hl⟩ = 0 := by simpa using h2
    have hgne : grp ⟨i, hi⟩ ≠ grp ⟨l, hl⟩ := fun h => hil ((hgrp_iff ⟨i, hi⟩ ⟨l, hl⟩).1 h)
    simp only [H, Matrix.of_apply, ite_eq_right hgne] at hH0
    have hinv_ne : (A.card : ℂ)⁻¹ * (p : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero hAC) (inv_ne_zero hpC)
    exact (mul_eq_zero.1 hH0).resolve_left hinv_ne
  obtain ⟨m_u, hmu_val, hmu⟩ := hm_of u
  have heq_m : m_u = m := by
    have : (m_u : ℝ) = (m : ℝ) := by rw [hmu_val, heq_tr u, ← heq_tr u0, ← hm_val]
    exact_mod_cast this
  rw [← heq_m]; exact hmu v

/-- **`ZMod (p^(n+1) * b)` class-size equation for every odd prime `p` and every `n : ℕ`.**
For a spectral pair `(A, B)` of size `p * c` in `ℤ/(p^(n+1) * b)` (`p ≥ 3` prime, `p ∤ b`,
`c ≠ 0`), for each class `s` modulo `p^n` of `A` there is a single `m s : ℕ`, common to all `p`
children modulo `p^(n+1)`, such that for every `u, t : Fin p` there is `r : ℕ` with
`|A_{s + p^n u mod p^(n+1)}| * |B_{t mod p}| = c * m s + |A| * r`. -/
theorem exists_card_class_eq_prime_pow {p b c n : ℕ} [Fact p.Prime] [NeZero b]
    (hp3 : 3 ≤ p) (hpb : Nat.Coprime p b)
    {A B : Finset (ZMod (p ^ (n + 1) * b))}
    (h : ZMod.IsSpectralPair A B) (hA : A.card = p * c) (hc : c ≠ 0) :
    ∃ m : Fin (p ^ n) → ℕ,
      (∀ s : Fin (p ^ n), m s = 0 → ∀ a ∈ A, ∀ a' ∈ A,
        a.val % p ^ n = s.val → a'.val % p ^ n = s.val →
        a.val % p ^ (n + 1) ≠ a'.val % p ^ (n + 1) →
        Qj B (modB (p ^ (n + 1)) b)
          (fun t => modB (p ^ (n + 1)) b t * (invP (p ^ (n + 1)) b : ZMod b))
          (fun t => modP (p ^ (n + 1)) b t * (invB p (n + 1) b : ZMod (p ^ (n + 1))))
          0 0 a a' = 0) ∧
      ∀ s : Fin (p ^ n), ∀ u t : Fin p, ∃ r : ℕ,
        (A.filter fun a => a.val % p ^ (n + 1) = s.val + p ^ n * u.val).card *
          (B.filter fun β => β.val % p = t.val).card = c * m s + A.card * r := by
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  have hrow := (rowOrth_of_isSpectralPair (e := n + 1) hpb h).1
  have hsum : ∀ a ∈ A, ∀ a' ∈ A, modP (p ^ (n + 1)) b a = modP (p ^ (n + 1)) b a' →
      ∑ β ∈ B, cc (modB (p ^ (n + 1)) b)
        (fun t => modB (p ^ (n + 1)) b t * (invP (p ^ (n + 1)) b : ZMod b)) a a' β =
          if a = a' then (A.card : ℂ) else 0 := fun a ha a' ha' hz => by
    by_cases haa : a = a'
    · subst haa; simp [cc, h.card_eq]
    · rw [ite_eq_right haa]
      have h1 := hrow 1 (fun hd => hp.ne_one (Nat.dvd_one.1 hd)) a ha a' ha' haa
      simpa only [hz, sub_self, mul_zero, zero_mul, AddChar.map_zero_eq_one, one_mul] using h1
  choose m hm0 hm using fun s : Fin (p ^ n) => card_child_mul_card_eq_of_rowOrth_prime_pow hp3 hrow
    h.card_eq hA hc hsum ((s.val : ℕ) : ZMod (p ^ (n + 1)))
  have hsp : ∀ s : Fin (p ^ n), (((s.val : ℕ) : ZMod (p ^ (n + 1))).val) % p ^ n = s.val := fun s => by
    have hlt : s.val < p ^ (n + 1) := s.isLt.trans_le (pow_le_pow_right₀ hp0 (Nat.le_succ n))
    rw [ZMod.val_natCast_of_lt hlt, Nat.mod_eq_of_lt s.isLt]
  have hvp : ∀ v : Fin p, (((v.val : ℕ) : ZMod (p ^ (n + 1))).val) % p ^ 1 = v.val := fun v => by
    have hlt : v.val < p ^ (n + 1) := v.isLt.trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
    rw [ZMod.val_natCast_of_lt hlt, pow_one, Nat.mod_eq_of_lt v.isLt]
  have hmodP_val : ∀ a : ZMod (p ^ (n + 1) * b), (modP (p ^ (n + 1)) b a).val = a.val % p ^ (n + 1) :=
    fun a => by
      rw [modP, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hb_inv_mod : (b * invB p (n + 1) b) % p = 1 := by
    have hcop : Nat.Coprime b (p ^ (n + 1)) := hpb.symm.pow_right (n + 1)
    have h1 : ((b : ZMod (p ^ (n + 1))) * (b : ZMod (p ^ (n + 1)))⁻¹) = 1 :=
      ZMod.coe_mul_inv_eq_one b hcop
    have h2 := congrArg ZMod.val h1
    have h1lt : 1 < p ^ (n + 1) := one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero n)
    rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_one'' h1lt.ne'] at h2
    have h3 : (b * invB p (n + 1) b) % p ^ (n + 1) = 1 := by
      simpa [invB, Nat.mod_mul_mod] using h2
    have h4 := congrArg (· % p) h3
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero n))] at h4
    simpa [Nat.mod_eq_of_lt (by omega : 1 < p)] using h4
  refine ⟨m, fun s hs0 a ha a' ha' hmod_a hmod_a' hne => ?_, fun s u t => ?_⟩
  · have h1 : (modP (p ^ (n + 1)) b a).val % p ^ n =
        (((s.val : ℕ) : ZMod (p ^ (n + 1))).val) % p ^ n := by
      rw [hmodP_val, hsp s, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ n)), hmod_a]
    have h2 : (modP (p ^ (n + 1)) b a').val % p ^ n =
        (((s.val : ℕ) : ZMod (p ^ (n + 1))).val) % p ^ n := by
      rw [hmodP_val, hsp s, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ n)), hmod_a']
    have hne' : (modP (p ^ (n + 1)) b a).val % p ^ (n + 1) ≠
        (modP (p ^ (n + 1)) b a').val % p ^ (n + 1) := by
      rw [hmodP_val, hmodP_val, Nat.mod_mod, Nat.mod_mod]; exact hne
    exact hm0 s hs0 a (mem_cl.2 ⟨ha, h1⟩) a' (mem_cl.2 ⟨ha', h2⟩) hne'
  · let k : ℕ := invB p (n + 1) b % p
    let v : Fin p := ⟨(t.val * k) % p, Nat.mod_lt _ hp0⟩
    obtain ⟨r, hr⟩ := hm s u v
    refine ⟨r, ?_⟩
    rw [← hr]
    congr 2
    · refine Finset.filter_congr fun a _ => ?_
      have hc_val : (child (n + 1) ((s.val : ℕ) : ZMod (p ^ (n + 1))) u.val).val =
          s.val + p ^ n * u.val := by
        rw [val_child (by omega) le_rfl _ u.isLt,
          show (n + 1 - 1 : ℕ) = n from by omega, hsp s]
      have hlt : s.val + p ^ n * u.val < p ^ (n + 1) := by
        have hs' := s.isLt
        have hu' : u.val + 1 ≤ p := u.isLt
        calc s.val + p ^ n * u.val
            < p ^ n + p ^ n * u.val := by omega
          _ = p ^ n * (u.val + 1) := by ring
          _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hu'
          _ = p ^ (n + 1) := (pow_succ p n).symm
      rw [hmodP_val, hc_val, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
    · refine Finset.filter_congr fun β _ => ?_
      have hw : (modP (p ^ (n + 1)) b β * (invB p (n + 1) b : ZMod (p ^ (n + 1)))).val % p =
          (β.val * k) % p := by
        rw [ZMod.val_mul, hmodP_val, ZMod.val_natCast,
          Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero n)),
          Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero n)),
          Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero n)), ← Nat.mul_mod]
        dsimp only [k]; rw [Nat.mul_mod_mod]
      have hv := hvp v
      rw [pow_one] at hv ⊢
      rw [hw, hv]
      constructor
      · intro hβ; dsimp [v]; rw [Nat.mul_mod, hβ, Nat.mod_mod]
      · intro hβ
        have hmul : (β.val * k * b) % p = (t.val * k * b) % p := by
          rw [Nat.mul_mod, hβ, ← Nat.mul_mod]
        have hkb : (k * b) % p = 1 := by
          simpa [k, mul_comm, Nat.mul_mod] using hb_inv_mod
        have h1 : (β.val * k * b) % p = β.val % p := by
          rw [mul_assoc, Nat.mul_mod, hkb, mul_one, Nat.mod_mod]
        have h2 : (t.val * k * b) % p = t.val := by
          rw [mul_assoc, Nat.mul_mod, hkb, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt t.isLt]
        rw [h1, h2] at hmul
        exact hmul

end TilingCanons
