module

public import Mathlib.GroupTheory.IndexNSmul
public import MusicConjectures.Chords.SandpileH2Assembly

/-!
# H₂, the torus types: the number of parts of the triads' quotients

Row T2 of `notes/problems/sandpile-h2-lean.md`, for the triads (`N = M`, `n₀ = v`). Modulo 3,
`𝔹` is read on its two branches (B: `branchU`, `branchV`), and `M` is what has no constant term
on either (`branch_of_mem_lineSub_v`, `exists_mem_lineSub_v_branch`, as `M = z𝔹 + ℤ₃[[z]] v`). By
Lemma 1 (C, `branch_xp`) the level `I_a M = z x₁' M + z x₂' M` has order above `d_a` on both
branches, and with `x₂'` of order exactly `d_a − 1` it reaches every pair of such orders. So the
coefficients `1, …, d_a` of the two branches identify `Q_a(M)/3` with `F₃^(2d_a)`
(`ker_coeffQ`, `coeffQ_surjective`, `index_nsmul_three_quot_v`), and by G2 `Q_a(M)` has
`2d_a − 1` parts: `|Q_a(M)[3]| = 3^(2d_a − 1)` (`card_torsionBy_three_quot_v`), torus §4 ("`F₃[P]/(b)`
is the branch cut at order `d`"), read here on the curve's side. The finiteness G2 asks for comes
from the graph side on `ℤ²/π^a O` (`index_nsmul_quot_level_ne_zero`).

Ours (elementary).
-/

@[expose] public section

open PowerSeries AddCommGroup IsLocalRing

namespace Sandpile

namespace CurveRing

/-- Both branches of an element of `M` vanish at `0`. -/
theorem branch_of_mem_lineSub_v {m : CurveRing} (hm : m ∈ lineSub v) :
    (X : (ZMod 3)⟦X⟧) ∣ branchU m ∧ (X : (ZMod 3)⟦X⟧) ∣ branchV m := by
  obtain ⟨l, c, rfl⟩ := exists_eq_of_mem_lineSub hm
  obtain ⟨w, hw, -⟩ := exists_branchU_z_eq
  refine ⟨⟨w * branchU c, ?_⟩, ⟨branchV (mk (const l)) + branchV c, ?_⟩⟩
  · rw [map_add, map_mul, map_mul, branchU_v, hw]; ring
  · rw [map_add, map_mul, map_mul, branchV_v, branchV_z]; ring

/-- **Elements of `M` with given branches**: any two series without constant term. -/
theorem exists_mem_lineSub_v_branch (P R : (ZMod 3)⟦X⟧) :
    ∃ m ∈ lineSub v, branchU m = X * P ∧ branchV m = X * R := by
  obtain ⟨w, hw, hw0, hw1⟩ := exists_branchU_z_eq
  -- `w` is a unit, with inverse `−(1 − X)`
  have hwinv : w * (-(1 - X)) = 1 := by linear_combination -hw1
  set c₀ : ZMod 3 := constantCoeff R + constantCoeff P
  obtain ⟨c, hcU, hcV⟩ := exists_branch_eq (P * (-(1 - X))) (R - C (c₀)) (by
    simp only [map_mul, map_neg, map_sub, map_one, constantCoeff_X, sub_zero, mul_neg, mul_one,
      constantCoeff_C, c₀]
    ring)
  refine ⟨z * c + (c₀.val : ℕ) • v, (lineSub v).add_mem (z_mul_mem_lineSub v c)
    ((lineSub v).nsmul_mem (mem_lineSub_of_sub_mem (by simp)) _), ?_, ?_⟩
  · rw [map_add, map_mul, map_nsmul, branchU_v, smul_zero, add_zero, hw, hcU]
    linear_combination (X * P) * hwinv
  · rw [map_add, map_mul, map_nsmul, branchV_v, branchV_z, hcV, nsmul_eq_mul]
    have : ((c₀.val : ℕ) : (ZMod 3)⟦X⟧) = C c₀ := by
      rw [map_natCast (C (R := ZMod 3)) c₀.val |>.symm, ZMod.natCast_zmod_val]
    rw [this]; ring

/-- The coefficients `1, …, d` of the two branches. -/
noncomputable def coeffPair (d : ℕ) : CurveRing →+ (Fin d → ZMod 3) × (Fin d → ZMod 3) where
  toFun b := (fun i : Fin d => coeff ((i : ℕ) + 1) (branchU b),
    fun i : Fin d => coeff ((i : ℕ) + 1) (branchV b))
  map_zero' := by ext <;> simp
  map_add' b b' := by ext <;> simp

theorem coeffPair_apply (d : ℕ) (b : CurveRing) :
    coeffPair d b =
      (fun i : Fin d => coeff ((i : ℕ) + 1) (branchU b),
        fun i : Fin d => coeff ((i : ℕ) + 1) (branchV b)) := rfl

theorem coeffPair_eq_zero_of_dvd {d : ℕ} {b : CurveRing}
    (hU : (X : (ZMod 3)⟦X⟧) ^ (d + 1) ∣ branchU b) (hV : (X : (ZMod 3)⟦X⟧) ^ (d + 1) ∣ branchV b) :
    coeffPair d b = 0 := by
  rw [coeffPair_apply]
  ext i
  · exact (X_pow_dvd_iff.1 hU) _ (by omega)
  · exact (X_pow_dvd_iff.1 hV) _ (by omega)

theorem coeffPair_three_mul (d : ℕ) (b : CurveRing) : coeffPair d (3 * b) = 0 := by
  have h3 : (3 : (ZMod 3)⟦X⟧) = 0 := three_eq_zero_series
  rw [coeffPair_apply]
  ext i <;> simp [map_mul, map_ofNat, h3]

/-- The two generators of the level `a`, and their orders. -/
theorem branch_xp_level (a : ℕ) :
    ∃ p q p' q' : (ZMod 3)⟦X⟧,
      branchU (xp (mulPiPow a (1, 0))) = X ^ (branchOrder a - 1) * p ∧
      branchV (xp (mulPiPow a (1, 0))) = X ^ (branchOrder a - 1) * q ∧
      constantCoeff p ≠ 0 ∧ constantCoeff q ≠ 0 ∧
      branchU (xp (mulPiPow a (2, -1))) = X ^ (branchOrder a - 1) * p' ∧
      branchV (xp (mulPiPow a (2, -1))) = X ^ (branchOrder a - 1) * q' := by
  have h₁ : mulPiPow a (2, -1) ≠ 0 := fun h =>
    by have := mulPiPow_injective a (h.trans (map_zero _).symm); simp at this
  have h₂ : mulPiPow a (1, 0) ≠ 0 := fun h =>
    by have := mulPiPow_injective a (h.trans (map_zero _).symm); simp at this
  have hv₁ := eisensteinVal_mulPiPow a (e := (2, -1)) (by simp)
  have hv₂ := eisensteinVal_mulPiPow a (e := (1, 0)) (by simp)
  simp only [eisensteinVal_two_neg_one, eisensteinVal_one_zero, zero_add] at hv₁ hv₂
  obtain ⟨p, q, hp, hq, hU, hV⟩ := branch_xp h₂
  obtain ⟨p', q', -, -, hU', hV'⟩ := branch_xp h₁
  rw [hv₂] at hU hV
  rw [hv₁, add_comm] at hU' hV'
  have hle : branchOrder a - 1 ≤ branchOrder (a + 1) - 1 := by
    have : branchOrder a ≤ branchOrder (a + 1) := branchOrder_mono (Nat.le_succ a)
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨p, q, X ^ e * p', X ^ e * q', hU, hV, hp, hq, ?_, ?_⟩
  · rw [hU', he, pow_add]; ring
  · rw [hV', he, pow_add]; ring

/-- **The level's part is invisible to the coefficients `1, …, d_a`.** -/
theorem coeffPair_levelSub (a : ℕ) {w : CurveRing} (hw : w ∈ levelSub v (level a)) :
    coeffPair (branchOrder a) w = 0 := by
  rw [level_eq, levelSub_closure_pair] at hw
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hw
  obtain ⟨p, q, p', q', hU, hV, -, -, hU', hV'⟩ := branch_xp_level a
  obtain ⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩ := branch_of_mem_lineSub_v hm₁
  obtain ⟨⟨r₂, hr₂⟩, ⟨s₂, hs₂⟩⟩ := branch_of_mem_lineSub_v hm₂
  obtain ⟨wz, hwz, -⟩ := exists_branchU_z_eq
  have hd : branchOrder a + 1 = 1 + (branchOrder a - 1) + 1 := by
    have := branchOrder_pos a; omega
  refine coeffPair_eq_zero_of_dvd ⟨wz * p' * r₁ + wz * p * r₂, ?_⟩
    ⟨q' * s₁ + q * s₂, ?_⟩
  · simp only [map_add, map_mul, hwz, hU', hU, hr₁, hr₂]
    rw [hd, pow_add, pow_add, pow_one]; ring
  · simp only [map_add, map_mul, branchV_z, hV', hV, hs₁, hs₂]
    rw [hd, pow_add, pow_add, pow_one]; ring

theorem dvd_of_coeffPair_eq_zero {d : ℕ} {b : CurveRing} (hb : b ∈ lineSub v)
    (h : coeffPair d b = 0) :
    (X : (ZMod 3)⟦X⟧) ^ (d + 1) ∣ branchU b ∧ (X : (ZMod 3)⟦X⟧) ^ (d + 1) ∣ branchV b := by
  obtain ⟨hU, hV⟩ := branch_of_mem_lineSub_v hb
  rw [coeffPair_apply, Prod.mk_eq_zero] at h
  refine ⟨X_pow_dvd_iff.2 fun m hm => ?_, X_pow_dvd_iff.2 fun m hm => ?_⟩
  · rcases m with _ | i
    · rw [coeff_zero_eq_constantCoeff_apply]; exact X_dvd_iff.1 hU
    · exact congrFun h.1 ⟨i, by omega⟩
  · rcases m with _ | i
    · rw [coeff_zero_eq_constantCoeff_apply]; exact X_dvd_iff.1 hV
    · exact congrFun h.2 ⟨i, by omega⟩

/-- **What the coefficients do not see is `3M + I_a M`.** -/
theorem exists_sub_three_mul_mem_levelSub (a : ℕ) {b : CurveRing} (hb : b ∈ lineSub v)
    (h : coeffPair (branchOrder a) b = 0) :
    ∃ t ∈ lineSub v, b - 3 * t ∈ levelSub v (level a) := by
  set d := branchOrder a
  have hd : 1 ≤ d := branchOrder_pos a
  obtain ⟨⟨P', hP'⟩, ⟨R', hR'⟩⟩ := dvd_of_coeffPair_eq_zero hb h
  obtain ⟨p, q, -, -, hU, hV, hp, hq, -, -⟩ := branch_xp_level a
  obtain ⟨wz, hwz, hwz0, -⟩ := exists_branchU_z_eq
  have hwp : constantCoeff (wz * p) ≠ 0 := by
    rw [map_mul, hwz0]; exact mul_ne_zero (by decide) hp
  obtain ⟨m, hm, hmU, hmV⟩ := exists_mem_lineSub_v_branch (P' * (wz * p)⁻¹) (R' * q⁻¹)
  set i := z * xp (mulPiPow a (1, 0)) * m
  have hi : i ∈ levelSub v (level a) := by
    rw [level_eq, levelSub_closure_pair]
    exact ⟨0, (lineSub v).zero_mem, m, hm, by ring⟩
  have hpow : (X : (ZMod 3)⟦X⟧) ^ (d + 1) = X * X ^ (d - 1) * X := by
    rw [← pow_succ', ← pow_succ]; congr 1; omega
  have hiU : branchU i = X ^ (d + 1) * P' := by
    simp only [i, map_mul, hwz, hU, hmU]
    rw [hpow]
    linear_combination (X * X ^ (d - 1) * X * P') * PowerSeries.mul_inv_cancel _ hwp
  have hiV : branchV i = X ^ (d + 1) * R' := by
    simp only [i, map_mul, branchV_z, hV, hmV]
    rw [hpow]
    linear_combination (X * X ^ (d - 1) * X * R') * PowerSeries.mul_inv_cancel _ hq
  obtain ⟨t, ht⟩ := (branchU_eq_zero_and_branchV_eq_zero_iff (b - i)).1
    ⟨by rw [map_sub, hiU, hP', sub_self], by rw [map_sub, hiV, hR', sub_self]⟩
  have hbi : b - i ∈ lineSub v := (lineSub v).sub_mem hb (levelSub_le_lineSub v _ hi)
  refine ⟨t, mem_lineSub_of_three_mul (Or.inr rfl) (ht ▸ hbi), ?_⟩
  rw [← ht, sub_sub_cancel]
  exact hi

/-- **Every pair of coefficients is reached.** -/
theorem exists_coeffPair_eq (d : ℕ) (αβ : (Fin d → ZMod 3) × (Fin d → ZMod 3)) :
    ∃ m ∈ lineSub v, coeffPair d m = αβ := by
  let ser (α : Fin d → ZMod 3) : (ZMod 3)⟦X⟧ :=
    PowerSeries.mk fun n => if h : n < d then α ⟨n, h⟩ else 0
  obtain ⟨m, hm, hmU, hmV⟩ := exists_mem_lineSub_v_branch (ser αβ.1) (ser αβ.2)
  refine ⟨m, hm, ?_⟩
  rw [coeffPair_apply, hmU, hmV]
  ext i <;> simp [ser, coeff_succ_X_mul, i.2]

theorem index_level_ne_zero (a : ℕ) : (level a).index ≠ 0 := by
  have h := AddSubgroup.index_dvd_of_le (show (nsmulAddMonoidHom (α := ℤ × ℤ) (3 ^ a)).range ≤
    level a by rintro _ ⟨x, rfl⟩; exact three_pow_smul_mem_level a x)
  rw [AddSubgroup.index_range_nsmul] at h
  exact ne_zero_of_dvd_ne_zero (by positivity) h

/-- `Q_a(N)/3^J` is finite: it has the size of the graph side on `ℤ²/π^a O` (G4). -/
theorem index_nsmul_quot_level_ne_zero {n₀ : CurveRing} (hn₀ : n₀ = 1 ∨ n₀ = v) (a J : ℕ) :
    (nsmulSubgroup (Quot n₀ (level a)) (3 ^ J)).index ≠ 0 := by
  classical
  have : (level a).FiniteIndex := ⟨index_level_ne_zero a⟩
  let _ : Fintype ((ℤ × ℤ) ⧸ level a) := Fintype.ofFinite _
  set π := QuotientAddGroup.mk' (level a)
  have hπ : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  have hker : π.ker = level a := QuotientAddGroup.ker_mk' _
  have hk : ((0 : ℤ), (3 : ℤ) ^ a) ∈ level a := by
    have := three_pow_smul_mem_level a (0, 1); simpa using this
  rcases hn₀ with rfl | rfl
  · rw [← index_graphSub_lapNote (level a) π hπ hker hk J]
    exact index_graphSub_ne_zero _ _
  · rw [← index_graphSub_lapTriad (level a) π hπ hker hk J]
    exact index_graphSub_ne_zero _ _

/-- The coefficients `1, …, d_a` on `Q_a(M)`. -/
noncomputable def coeffQ (a : ℕ) :
    Quot v (level a) →+ (Fin (branchOrder a) → ZMod 3) × (Fin (branchOrder a) → ZMod 3) :=
  QuotientAddGroup.lift _ ((coeffPair (branchOrder a)).comp (lineSub v).subtype) fun _ hw =>
    coeffPair_levelSub a (AddSubgroup.mem_addSubgroupOf.1 hw)

theorem ker_coeffQ (a : ℕ) : (coeffQ a).ker = nsmulSubgroup (Quot v (level a)) 3 := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H b =>
    rw [AddMonoidHom.mem_ker, mem_nsmulSubgroup_iff]
    change coeffPair _ (b : CurveRing) = 0 ↔ _
    constructor
    · intro h
      obtain ⟨t, ht, hbt⟩ := exists_sub_three_mul_mem_levelSub a b.2 h
      refine ⟨(⟨t, ht⟩ : lineSub v), ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
      refine AddSubgroup.mem_addSubgroupOf.2 ?_
      have : ((-(3 • (⟨t, ht⟩ : lineSub v)) + b : lineSub v) : CurveRing) = b - 3 * t := by
        simp [nsmul_eq_mul]; ring
      rw [this]
      exact hbt
    · rintro ⟨y, hy⟩
      induction y using QuotientAddGroup.induction_on with
      | H c =>
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hy
        have h1 := coeffPair_levelSub a (AddSubgroup.mem_addSubgroupOf.1 hy)
        have h2 : (((3 • c : lineSub v) : CurveRing)) = 3 * c := by simp [nsmul_eq_mul]
        rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, map_add, map_neg, h2,
          coeffPair_three_mul, neg_zero, zero_add] at h1
        exact h1

theorem coeffQ_surjective (a : ℕ) : Function.Surjective (coeffQ a) := by
  intro αβ
  obtain ⟨m, hm, h⟩ := exists_coeffPair_eq (branchOrder a) αβ
  exact ⟨((⟨m, hm⟩ : lineSub v) : Quot v (level a)), h⟩

/-- **T2 for the triads**: `|Q_a(M)/3| = 3^(2 d_a)`. -/
theorem index_nsmul_three_quot_v (a : ℕ) :
    (nsmulSubgroup (Quot v (level a)) 3).index = 3 ^ (2 * branchOrder a) := by
  rw [← ker_coeffQ, AddSubgroup.index_ker, (AddMonoidHom.range_eq_top.2 (coeffQ_surjective a)),
    AddSubgroup.card_top, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  ring

/-- **T2 for the triads, parts**: `Q_a(M)` has `2d_a − 1` parts, `|Q_a(M)[3]| = 3^(2d_a − 1)`. -/
theorem card_torsionBy_three_quot_v (a : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Quot v (level a)) ((3 ^ 1 : ℕ) : ℤ)) =
      3 ^ (2 * branchOrder a - 1) := by
  have h := card_torsionBy_quot_mul_eq_index (Or.inr rfl) (three_pow_smul_mem_level a)
    (index_nsmul_quot_level_ne_zero (Or.inr rfl) a) 1
  rw [pow_one, index_nsmul_three_quot_v] at h
  have hd : 2 * branchOrder a = 2 * branchOrder a - 1 + 1 := by
    have := branchOrder_pos a; omega
  rw [hd, pow_succ] at h
  rw [pow_one]
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h

end CurveRing

end Sandpile
