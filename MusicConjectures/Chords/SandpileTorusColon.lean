module

public import MusicConjectures.Chords.SandpileStepCount
public import MusicConjectures.Chords.SandpileTorusParts
public import MusicConjectures.Chords.SandpileTorusSteps

/-!
# H₂, the torus types: the level steps of the triads

Row T3 of `notes/problems/sandpile-h2-lean.md`. For `b ≥ 1`, the step `Q_(b+1)(M) → Q_b(M)`
between the triads' quotients at the levels `π^(b+1) O ⊂ π^b O` has kernel exactly the
3-torsion (`ker_quotientMap_level_v`); T1 gave one inclusion, and the other, the colon
`(I_(b+1) M : 3) = I_b M` (`mem_levelSub_v_of_three_mul`), comes from a count, since a colon read
on the values at `z = 0` alone does not hold.

**The count** (`relIndex_levelSub_v_succ`): `[I_b M : I_(b+1) M] = 3^(2d_(b+1) − 1)`, as many as
`Q_(b+1)(M)[3]` (T2). Write `J_b = (x₂, x₁)` for the ideal of the level (D) and `z J_b ⊃ I_b M`.

* `[z J_b : z J_(b+1)] = 3^(2d_(b+1) − 2)` (`relIndex_idealOf_level_succ`): since
  `J_b = J_(b+1) : 3` (D) and `𝔹/J_(b+1)` is finite (`index_ne_zero_of_pow_mem`), the step is
  `|𝔹/(J_(b+1) + 3𝔹)|` (`relIndex_eq_index_sup_of_colon`), counted on the branches modulo 3:
  the coefficients below `d − 1` of both branches and one combination of those of order `d − 1`
  (`index_span_pair_sup_three`).
* `[z J : I M]` is the index of the pairs `(s, t) ∈ ℤ₃²` with `z(x₂ s + x₁ t) ∈ I M`
  (`relIndex_pairSub_zSpan`), as `𝔹 = ℤ₃ + M` (`exists_sub_constHom_mem`). For a regular pair
  the only relations are `(x₁, −x₂)` (`exists_eq_of_mul_add_mul_eq_zero`, after Simon–Strooker),
  so these pairs are those with `s − r x₁ ∈ M`, `t + r x₂ ∈ M` for some `r` (`mem_kSet_iff`).
  From level `b` to `b + 1` the basis `(x₂, x₁)` becomes `(x₂, Φ x₁)` with `Φ ≡ 3` modulo `z`,
  and the pairs become `(3s, t)` (`kSet_succ_eq_map`): the index grows by 3. It is finite: the
  pairs hold `3^(b+1) ℤ₃²`, with explicit `r` built from `x̄₁ = ū^b (ū − 1)`
  (`kSet_index_ne_zero`).

So `[I_b M : I_(b+1) M] = 3^(2d_(b+1) − 2) · 3`: torus §4, "Orders", read here with the ideal
colon of D in place of the Koszul complexes.

Ours (elementary).
-/

@[expose] public section

open PowerSeries AddCommGroup IsLocalRing

namespace Sandpile

/-- An ideal whose sum with `(x)` has finite index, and which contains a power of `x`, has
finite index. -/
theorem index_ne_zero_of_pow_mem {R : Type*} [CommRing R] (I : Ideal R) (x : R) {c : ℕ}
    (hc : x ^ c ∈ I) (h : (I ⊔ Ideal.span {x}).toAddSubgroup.index ≠ 0) :
    I.toAddSubgroup.index ≠ 0 := by
  have key : ∀ k, (I ⊔ Ideal.span {x ^ k}).toAddSubgroup.index ≠ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set K := (I ⊔ Ideal.span {x ^ k}).toAddSubgroup
      set H := (I ⊔ Ideal.span {x ^ (k + 1)}).toAddSubgroup
      have hHK : H ≤ K := fun y hy => by
        refine (sup_le_sup_left (Ideal.span_singleton_le_span_singleton.2
          (pow_dvd_pow x (Nat.le_succ k))) I) hy
      let f : R →+ R := AddMonoidHom.mulLeft (x ^ k)
      have hK : K ≤ H ⊔ f.range := by
        intro y hy
        obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hj
        exact AddSubgroup.add_mem_sup (show i ∈ H from Ideal.mem_sup_left hi)
          ⟨r, by simp [f, mul_comm]⟩
      have hcomap : (I ⊔ Ideal.span {x}).toAddSubgroup ≤ H.comap f := by
        intro y hy
        obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hj
        change x ^ k * (i + r * x) ∈ I ⊔ Ideal.span {x ^ (k + 1)}
        rw [mul_add]
        exact Submodule.add_mem _ (Ideal.mem_sup_left (I.mul_mem_left _ hi))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨r, by ring⟩))
      have hrel : H.relIndex K ≠ 0 := by
        intro h0
        have h1 : H.relIndex (H ⊔ f.range) = 0 := AddSubgroup.relIndex_eq_zero_of_le_right hK h0
        rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.index_comap] at h1
        exact h (Nat.eq_zero_of_zero_dvd (h1 ▸ AddSubgroup.index_dvd_of_le hcomap))
      rw [← AddSubgroup.relIndex_mul_index hHK]
      exact mul_ne_zero hrel ih
  have := key c
  rwa [sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem I).2 hc)] at this

/-- **A step of an ideal with a colon**: if `J = J' : x` and `J'` has finite index, then
`[J : J'] = [R : J' + (x)]`. -/
theorem relIndex_eq_index_sup_of_colon {R : Type*} [CommRing R] {J J' : Ideal R} (x : R)
    (hJ : ∀ y, y ∈ J ↔ x * y ∈ J') (hfin : J'.toAddSubgroup.index ≠ 0) :
    J'.toAddSubgroup.relIndex J.toAddSubgroup = (J' ⊔ Ideal.span {x}).toAddSubgroup.index := by
  let f : R →+ R := AddMonoidHom.mulLeft x
  have hle : J'.toAddSubgroup ≤ J.toAddSubgroup := fun y hy => (hJ y).2 (J'.mul_mem_left x hy)
  have hcomap : J.toAddSubgroup = J'.toAddSubgroup.comap f := by
    ext y; exact hJ y
  have hsup : (J' ⊔ Ideal.span {x}).toAddSubgroup = J'.toAddSubgroup ⊔ f.range := by
    apply le_antisymm
    · intro y hy
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hj
      exact AddSubgroup.add_mem_sup hi ⟨r, by simp [f, mul_comm]⟩
    · refine sup_le (fun y hy => Ideal.mem_sup_left hy) ?_
      rintro _ ⟨r, rfl⟩
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨r, by simp [f, mul_comm]⟩)
  have h1 := AddSubgroup.relIndex_mul_index hle
  have h2 := AddSubgroup.relIndex_mul_index
    (le_sup_left : J'.toAddSubgroup ≤ J'.toAddSubgroup ⊔ f.range)
  have h3 : J.toAddSubgroup.index = J'.toAddSubgroup.relIndex (J'.toAddSubgroup ⊔ f.range) := by
    rw [hcomap, AddSubgroup.index_comap, AddSubgroup.relIndex_sup_left]
  rw [h3, ← h2, mul_comm] at h1
  rw [hsup]
  rw [← h2] at hfin
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (left_ne_zero_of_mul hfin)) h1

namespace CurveRing

/-- `𝔹 = ℤ₃ + M`. -/
theorem exists_sub_constHom_mem (b : CurveRing) : ∃ l, b - constHom l ∈ lineSub v := by
  obtain ⟨l₁, l₂, t, rfl⟩ := exists_eq_const_add b
  have hH := mk_const_half_mul_two
  have hz := z_mul_one_sub_u
  refine ⟨l₁ + 3 * l₂, (mem_lineSub).2 ⟨-(l₂ * half), ?_⟩⟩
  refine Ideal.mem_span_singleton'.2
    ⟨t + constHom l₂ * mk (const half) * (1 - u), ?_⟩
  simp only [map_add, map_mul, map_neg, map_ofNat, constHom_apply, const] at *
  linear_combination (-(mk (C (C l₂))) * u - mk (C (C l₂)) * (3 - 2 * u)) * hH +
    mk (C (C l₂)) * mk (C (C half)) * hz

/-- `M` is a module over the constants. -/
theorem constHom_mul_mem {w : CurveRing} (l : ℤ_[3]) (hw : w ∈ lineSub v) :
    constHom l * w ∈ lineSub v := by
  refine mul_mem_lineSub ?_ hw
  exact (mem_lineSub).2 ⟨l, by simp [constHom_apply]⟩

/-- `z · (p, q)`, as an additive subgroup. -/
noncomputable def zSpan (p q : CurveRing) : AddSubgroup CurveRing :=
  (Ideal.span {p, q}).toAddSubgroup.map (AddMonoidHom.mulLeft z)

theorem mem_zSpan {p q y : CurveRing} : y ∈ zSpan p q ↔ ∃ c d, y = z * p * c + z * q * d := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hw
    exact ⟨c, d, by simp; ring⟩
  · rintro ⟨c, d, rfl⟩
    exact ⟨c * p + d * q, Ideal.mem_span_pair.2 ⟨c, d, rfl⟩, by simp; ring⟩

theorem pairSub_le_zSpan (p q : CurveRing) : pairSub v p q ≤ zSpan p q := by
  rintro _ ⟨a, -, b, -, rfl⟩
  exact mem_zSpan.2 ⟨a, b, rfl⟩

/-- `(s, t) ↦ z p s + z q t`. -/
noncomputable def pairHom (p q : CurveRing) : ℤ_[3] × ℤ_[3] →+ CurveRing where
  toFun st := z * p * constHom st.1 + z * q * constHom st.2
  map_zero' := by simp
  map_add' a b := by simp; ring

theorem pairHom_apply (p q : CurveRing) (st : ℤ_[3] × ℤ_[3]) :
    pairHom p q st = z * p * constHom st.1 + z * q * constHom st.2 := rfl

theorem zSpan_eq_sup (p q : CurveRing) : zSpan p q = pairSub v p q ⊔ (pairHom p q).range := by
  apply le_antisymm
  · intro y hy
    obtain ⟨c, d, rfl⟩ := mem_zSpan.1 hy
    obtain ⟨l, hl⟩ := exists_sub_constHom_mem c
    obtain ⟨l', hl'⟩ := exists_sub_constHom_mem d
    have : z * p * c + z * q * d = (z * p * (c - constHom l) + z * q * (d - constHom l')) +
        pairHom p q (l, l') := by rw [pairHom_apply]; ring
    rw [this]
    exact AddSubgroup.add_mem_sup ⟨_, hl, _, hl', rfl⟩ ⟨_, rfl⟩
  · refine sup_le (pairSub_le_zSpan p q) ?_
    rintro _ ⟨st, rfl⟩
    exact mem_zSpan.2 ⟨_, _, rfl⟩

/-- The pairs `(s, t)` with `z p s + z q t ∈ z (pM + qM)`. -/
noncomputable def kSet (p q : CurveRing) : AddSubgroup (ℤ_[3] × ℤ_[3]) :=
  (pairSub v p q).comap (pairHom p q)

theorem relIndex_pairSub_zSpan (p q : CurveRing) :
    (pairSub v p q).relIndex (zSpan p q) = (kSet p q).index := by
  rw [zSpan_eq_sup, AddSubgroup.relIndex_sup_left, kSet, AddSubgroup.index_comap]

/-- **The pairs of a regular pair** (the relations `(q, −p)` only): `(s, t)` is in `kSet p q`
when `s − r q` and `t + r p` lie in `M` for some `r`. -/
theorem mem_kSet_iff {p q : CurveRing}
    (hsyz : ∀ c d : CurveRing, c * p + d * q = 0 → ∃ r, c = r * q ∧ d = -(r * p))
    (st : ℤ_[3] × ℤ_[3]) :
    st ∈ kSet p q ↔ ∃ r, constHom st.1 - r * q ∈ lineSub v ∧ constHom st.2 + r * p ∈ lineSub v := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [pairHom_apply] at hab
    have h0 : (constHom st.1 - a) * p + (constHom st.2 - b) * q = 0 := by
      apply mul_left_cancel₀ z_ne_zero
      linear_combination hab
    obtain ⟨r, hr₁, hr₂⟩ := hsyz _ _ h0
    exact ⟨r, by rwa [show constHom st.1 - r * q = a by linear_combination hr₁],
      by rwa [show constHom st.2 + r * p = b by linear_combination hr₂]⟩
  · rintro ⟨r, h₁, h₂⟩
    exact ⟨_, h₁, _, h₂, by rw [pairHom_apply]; ring⟩

/-! ### The level `π^b O` -/

/-- `x̄p(π e) = ū x̄p(e)`. -/
theorem xp_mulPi_sub_mem (e : ℤ × ℤ) : xp (mulPi e) - u * xp e ∈ Ideal.span {z} := by
  have h₁ := xp_sub_mem (mulPi e)
  have h₂ := xp_sub_mem e
  have h₃ := u_sq_sub_mem
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h₁
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h₂
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h₃
  refine Ideal.mem_span_singleton'.2 ⟨a - u * b - (e.1 : CurveRing) * c, ?_⟩
  rw [show ((mulPi e).1 : CurveRing) = 2 * e.1 + e.2 by simp,
    show ((mulPi e).2 : CurveRing) = e.2 - e.1 by simp] at ha
  linear_combination ha - u * hb - (e.1 : CurveRing) * hc

/-- `x̄p(π^b e) = ū^b x̄p(e)`. -/
theorem xp_mulPiPow_sub_mem (b : ℕ) (e : ℤ × ℤ) :
    xp (mulPiPow b e) - u ^ b * xp e ∈ Ideal.span {z} := by
  induction b with
  | zero => simp [mulPiPow]
  | succ b ih =>
    rw [mulPiPow_succ']
    have h := xp_mulPi_sub_mem (mulPiPow b e)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ih
    exact Ideal.mem_span_singleton'.2 ⟨a + u * c, by linear_combination ha + u * hc⟩

/-- The relations of the level `b`'s basis `x₂ = x̄p(π^b(2, −1))`, `x₁ = x̄p(π^b(1, 0))`. -/
theorem syz_level {b : ℕ} (hb : 1 ≤ b) (c d : CurveRing)
    (h : c * xp (mulPiPow b (2, -1)) + d * xp (mulPiPow b (1, 0)) = 0) :
    ∃ r, c = r * xp (mulPiPow b (1, 0)) ∧ d = -(r * xp (mulPiPow b (2, -1))) := by
  have hreg := (colon_three_idealOf_level b hb).1
  have hx₂ : IsSMulRegular CurveRing (xp (mulPiPow b (2, -1))) :=
    ((RingTheory.Sequence.isWeaklyRegular_cons_iff CurveRing _ _).1 hreg).1
  set x₁ := xp (mulPiPow b (1, 0))
  set x₂ := xp (mulPiPow b (2, -1))
  set Φ := 3 + 3 * (z * x₁) + (z * x₁) ^ 2
  have hy : xp (3 • mulPiPow b (1, 0)) = Φ * x₁ := xp_three_mul _
  obtain ⟨t, ht₁, ht₂⟩ := RingTheory.Sequence.IsWeaklyRegular.exists_eq_of_mul_add_mul_eq_zero
    hreg (p := Φ * c) (q := d) (by rw [hy]; linear_combination Φ * h)
  refine ⟨t, hx₂ ?_, ht₂⟩
  simp only [smul_eq_mul]
  linear_combination h - x₁ * ht₂

/-- The relations of the level `b + 1`'s basis `x₂`, `x̄p(3 π^b(1, 0))`. -/
theorem syz_level_succ {b : ℕ} (hb : 1 ≤ b) (c d : CurveRing)
    (h : c * xp (mulPiPow b (2, -1)) + d * xp (3 • mulPiPow b (1, 0)) = 0) :
    ∃ r, c = r * xp (3 • mulPiPow b (1, 0)) ∧ d = -(r * xp (mulPiPow b (2, -1))) :=
  RingTheory.Sequence.IsWeaklyRegular.exists_eq_of_mul_add_mul_eq_zero
    (colon_three_idealOf_level b hb).1 h

/-- An integer `s` with `s − 3 w ∈ M` is a multiple of 3. -/
theorem exists_eq_three_mul_of_mem {s : ℤ_[3]} {w : CurveRing}
    (h : constHom s - 3 * w ∈ lineSub v) : ∃ σ, s = 3 * σ := by
  apply exists_eq_three_mul
  obtain ⟨hU, -⟩ := branch_of_mem_lineSub_v h
  rw [map_sub, map_mul, map_ofNat, three_eq_zero_series, zero_mul, sub_zero, constHom_apply,
    branchU_const, X_dvd_iff, constantCoeff_C] at hU
  exact hU

/-- `(s, t) ↦ (3 s, t)`. -/
noncomputable def triple₁ : ℤ_[3] × ℤ_[3] →+ ℤ_[3] × ℤ_[3] where
  toFun st := (3 * st.1, st.2)
  map_zero' := by simp
  map_add' a b := by ext <;> simp [mul_add]

@[simp] theorem triple₁_apply (st : ℤ_[3] × ℤ_[3]) : triple₁ st = (3 * st.1, st.2) := rfl

theorem triple₁_injective : Function.Injective triple₁ := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [triple₁_apply, Prod.mk.injEq] at h
  obtain ⟨h₁, rfl⟩ := h
  rw [mul_right_inj' (by norm_num)] at h₁
  rw [h₁]

theorem index_range_triple₁ : triple₁.range.index = 3 := by
  set f := red.toAddMonoidHom.comp (AddMonoidHom.fst ℤ_[3] ℤ_[3])
  have : triple₁.range = f.ker := by
    ext ⟨a, b⟩
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨⟨c, d⟩, h⟩
      simp only [triple₁_apply, Prod.mk.injEq] at h
      simp only [f, ← h.1, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst,
        RingHom.toAddMonoidHom_eq_coe]
      change red (3 * c) = 0
      rw [map_mul]
      exact mul_eq_zero_of_left (by rw [map_ofNat]; decide) (red c)
    · intro h
      obtain ⟨c, rfl⟩ := exists_eq_three_mul (x := a) h
      exact ⟨(c, b), by simp⟩
  have hs : Function.Surjective f := fun y => by
    obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective red y
    exact ⟨(a, 0), rfl⟩
  rw [this, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top,
    Nat.card_zmod]

/-- **The pairs grow by 3 along a level step**: `kSet x₂ x̄p(3π^b(1,0)) = (3, 1) · kSet x₂ x₁`. -/
theorem kSet_succ_eq_map {b : ℕ} (hb : 1 ≤ b) :
    kSet (xp (mulPiPow b (2, -1))) (xp (3 • mulPiPow b (1, 0))) =
      (kSet (xp (mulPiPow b (2, -1))) (xp (mulPiPow b (1, 0)))).map triple₁ := by
  set x₁ := xp (mulPiPow b (1, 0))
  set x₂ := xp (mulPiPow b (2, -1))
  have hy : xp (3 • mulPiPow b (1, 0)) = (3 + 3 * (z * x₁) + (z * x₁) ^ 2) * x₁ := xp_three_mul _
  have hdiff (r : CurveRing) : r * xp (3 • mulPiPow b (1, 0)) - 3 * (r * x₁) =
      z * (r * x₁ * (3 * x₁ + z * x₁ ^ 2)) := by rw [hy]; ring
  ext ⟨s, t⟩
  rw [mem_kSet_iff (syz_level_succ hb), AddSubgroup.mem_map]
  constructor
  · rintro ⟨r, h₁, h₂⟩
    have h₃ : constHom s - 3 * (r * x₁) ∈ lineSub v := by
      have := (lineSub v).add_mem h₁ (z_mul_mem_lineSub v (r * x₁ * (3 * x₁ + z * x₁ ^ 2)))
      rwa [← hdiff, sub_add_sub_cancel] at this
    obtain ⟨σ, rfl⟩ := exists_eq_three_mul_of_mem h₃
    refine ⟨(σ, t), (mem_kSet_iff (syz_level hb) _).2 ⟨r, ?_, h₂⟩, by simp⟩
    refine mem_lineSub_of_three_mul (Or.inr rfl) ?_
    rw [show 3 * (constHom σ - r * x₁) = constHom (3 * σ) - 3 * (r * x₁) by
      rw [map_mul, map_ofNat]; ring]
    exact h₃
  · rintro ⟨⟨σ, t'⟩, hmem, hst⟩
    simp only [triple₁_apply, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨r, h₁, h₂⟩ := (mem_kSet_iff (syz_level hb) _).1 hmem
    refine ⟨r, ?_, h₂⟩
    have := (lineSub v).sub_mem ((lineSub v).nsmul_mem h₁ 3)
      (z_mul_mem_lineSub v (r * x₁ * (3 * x₁ + z * x₁ ^ 2)))
    convert this using 1
    rw [← hdiff, nsmul_eq_mul, map_mul, map_ofNat]
    push_cast; ring

theorem xp_level_two_neg_one (b : ℕ) :
    xp (mulPiPow b (2, -1)) - u * xp (mulPiPow b (1, 0)) ∈ Ideal.span {z} := by
  have : mulPiPow b (2, -1) = mulPi (mulPiPow b (1, 0)) := by
    rw [← mulPiPow_succ']; rfl
  rw [this]
  exact xp_mulPi_sub_mem _

/-- An element `r₁` with `r₁ x̄₁ = 3^b`: `x̄₁ = ū^b (ū − 1)` and `3 = ū (3 − ū)`. -/
theorem exists_mul_xp_level_sub_mem (b : ℕ) :
    ∃ r₁, r₁ * xp (mulPiPow b (1, 0)) - 3 ^ b ∈ Ideal.span {z} := by
  have hunit : IsUnit (u - 1 : CurveRing) := (isUnit_iff _).2 (by
    rw [map_sub, map_one, branchU_u]; simp)
  obtain ⟨ι, hι⟩ := hunit.exists_left_inv
  have h₁ := xp_mulPiPow_sub_mem b (1, 0)
  rw [xp_one_zero] at h₁
  have h₂ : ((3 - u) * u) ^ b - 3 ^ b ∈ Ideal.span {(z : CurveRing)} := by
    refine Ideal.mem_span_singleton.2 (dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ b))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 u_sq_sub_mem
    exact ⟨-c, by linear_combination hc⟩
  refine ⟨(3 - u) ^ b * ι, ?_⟩
  have : (3 - u) ^ b * ι * xp (mulPiPow b (1, 0)) - 3 ^ b =
      (3 - u) ^ b * ι * (xp (mulPiPow b (1, 0)) - u ^ b * (u - 1)) +
        (((3 - u) * u) ^ b - 3 ^ b) := by
    rw [mul_pow]
    linear_combination (3 - u) ^ b * u ^ b * hι
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₁) h₂

/-- **The pairs of a level have finite index.** -/
theorem kSet_index_ne_zero {b : ℕ} (hb : 1 ≤ b) :
    (kSet (xp (mulPiPow b (2, -1))) (xp (mulPiPow b (1, 0)))).index ≠ 0 := by
  obtain ⟨r₁, hr₁⟩ := exists_mul_xp_level_sub_mem b
  obtain ⟨w₁, hw₁⟩ := Ideal.mem_span_singleton'.1 hr₁
  obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton'.1 (xp_level_two_neg_one b)
  set x₁ := xp (mulPiPow b (1, 0))
  set x₂ := xp (mulPiPow b (2, -1))
  set K := kSet x₂ x₁
  have hH := mk_const_half_mul_two
  have hz := z_mul_one_sub_u
  have huv := u_mul_v
  have hzmem (w : CurveRing) : w * z ∈ lineSub v :=
    mul_comm z w ▸ z_mul_mem_lineSub v w
  have hH' : constHom half * 2 = 1 := hH
  have E₁ (l : ℤ_[3]) : (3 ^ b * l, -(3 ^ (b + 1) * l)) ∈ K := by
    refine (mem_kSet_iff (syz_level hb) _).2 ⟨constHom l * r₁, ?_, ?_⟩
    · have : constHom (3 ^ b * l) - constHom l * r₁ * x₁ = (-(constHom l * w₁)) * z := by
        rw [map_mul, map_pow, map_ofNat]; linear_combination (constHom l) * hw₁
      rw [this]; exact hzmem _
    · refine (mem_lineSub).2 ⟨-(3 ^ b * l * half), Ideal.mem_span_singleton'.2
        ⟨constHom l * (r₁ * w₂ + u * w₁ + 3 ^ b * constHom half * (1 - u)), ?_⟩⟩
      rw [← constHom_apply]
      simp only [map_neg, map_mul, map_pow, map_ofNat]
      linear_combination constHom l * r₁ * hw₂ + constHom l * u * hw₁ +
        constHom l * 3 ^ b * constHom half * hz + constHom l * 3 ^ b * (u - 3) * hH'
  have E₂ (l : ℤ_[3]) : ((0 : ℤ_[3]), 6 * 3 ^ b * l) ∈ K := by
    refine (mem_kSet_iff (syz_level hb) _).2 ⟨-(constHom l * r₁ * v), ?_, ?_⟩
    · refine (mem_lineSub).2 ⟨l * 3 ^ b, Ideal.mem_span_singleton'.2
        ⟨constHom l * v * w₁, ?_⟩⟩
      rw [← constHom_apply]
      simp only [map_zero, map_mul, map_pow, map_ofNat]
      linear_combination constHom l * v * hw₁
    · have : constHom (6 * 3 ^ b * l) + -(constHom l * r₁ * v) * x₂ =
          (-(constHom l) * (6 * w₁ + r₁ * v * w₂)) * z := by
        rw [map_mul, map_mul, map_pow, map_ofNat, map_ofNat]
        linear_combination 6 * constHom l * hw₁ + constHom l * r₁ * v * hw₂ -
          constHom l * r₁ * x₁ * huv
      rw [this]; exact hzmem _
  -- `K` holds `3^(b+1) ℤ₃²`.
  set S := (PadicInt.toZModPow (p := 3) (b + 1)).toAddMonoidHom.ker
  have hS : (S.prod S) ≤ K := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs' : s ∈ RingHom.ker (PadicInt.toZModPow (p := 3) (b + 1)) := hs
    have ht' : t ∈ RingHom.ker (PadicInt.toZModPow (p := 3) (b + 1)) := ht
    rw [PadicInt.ker_toZModPow] at hs' ht'
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hs'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
    simp only [Nat.cast_ofNat]
    have h2 := two_mul_half
    have : ((a * (3 : ℤ_[3]) ^ (b + 1)), (c * (3 : ℤ_[3]) ^ (b + 1))) =
        (3 ^ b * (3 * a), -(3 ^ (b + 1) * (3 * a))) + ((0 : ℤ_[3]), 6 * 3 ^ b * (3 * a * half)) +
          ((0 : ℤ_[3]), 6 * 3 ^ b * (c * half)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, add_zero]; ring
      · simp only [Prod.snd_add]
        linear_combination (-(9 * 3 ^ b * a) - 3 * 3 ^ b * c) * h2
    rw [this]
    exact K.add_mem (K.add_mem (E₁ _) (E₂ _)) (E₂ _)
  have hSfin : S.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  refine fun h0 => ?_
  have := AddSubgroup.index_dvd_of_le hS
  rw [h0, AddSubgroup.index_prod] at this
  exact mul_ne_zero hSfin hSfin (Nat.eq_zero_of_zero_dvd this)

/-! ### `|𝔹/(J + 3𝔹)|` by the branches -/

/-- The coefficients `0, …, d − 2` of the first branch, `1, …, d − 2` of the second, and one
combination of the coefficients `d − 1`. -/
noncomputable def psiMap (d : ℕ) (p₀ q₀ : ZMod 3) :
    CurveRing →+ (Fin (d - 1) → ZMod 3) × (Fin (d - 2) → ZMod 3) × ZMod 3 where
  toFun f := (fun i : Fin (d - 1) => coeff (i : ℕ) (branchU f),
    fun i : Fin (d - 2) => coeff ((i : ℕ) + 1) (branchV f),
    q₀ * coeff (d - 1) (branchU f) - p₀ * coeff (d - 1) (branchV f))
  map_zero' := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_) <;> simp
  map_add' a b := by
    simp only [map_add]
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun i => rfl) ?_)
    simp only [Prod.snd_add]; ring

theorem psiMap_apply (d : ℕ) (p₀ q₀ : ZMod 3) (f : CurveRing) :
    psiMap d p₀ q₀ f = (fun i : Fin (d - 1) => coeff (i : ℕ) (branchU f),
      fun i : Fin (d - 2) => coeff ((i : ℕ) + 1) (branchV f),
      q₀ * coeff (d - 1) (branchU f) - p₀ * coeff (d - 1) (branchV f)) := rfl

theorem psiMap_eq_zero_of_dvd {d : ℕ} (hd : 1 ≤ d) (p₀ q₀ : ZMod 3) {f : CurveRing}
    (hU : (X : (ZMod 3)⟦X⟧) ^ d ∣ branchU f) (hV : (X : (ZMod 3)⟦X⟧) ^ d ∣ branchV f) :
    psiMap d p₀ q₀ f = 0 := by
  rw [psiMap_apply]
  have hU' := X_pow_dvd_iff.1 hU
  have hV' := X_pow_dvd_iff.1 hV
  refine Prod.ext (funext fun i => hU' _ (by omega)) (Prod.ext (funext fun i => hV' _ (by omega)) ?_)
  change _ - _ = 0
  rw [hU' _ (by omega), hV' _ (by omega)]; ring

/-- **`|𝔹/((y₁, y₂) + 3𝔹)| = 3^(2d − 2)`** when `y₂` has order `d − 1` on both branches and `y₁`
order at least `d`. -/
theorem index_span_pair_sup_three {d : ℕ} (hd : 2 ≤ d) {y₁ y₂ : CurveRing}
    {p q : (ZMod 3)⟦X⟧} (hp : constantCoeff p ≠ 0) (hq : constantCoeff q ≠ 0)
    (hU : branchU y₂ = X ^ (d - 1) * p) (hV : branchV y₂ = X ^ (d - 1) * q)
    (hU₁ : (X : (ZMod 3)⟦X⟧) ^ d ∣ branchU y₁) (hV₁ : (X : (ZMod 3)⟦X⟧) ^ d ∣ branchV y₁) :
    (Ideal.span {y₁, y₂} ⊔ Ideal.span {(3 : CurveRing)}).toAddSubgroup.index = 3 ^ (2 * d - 2) := by
  set p₀ := constantCoeff p
  set q₀ := constantCoeff q
  set ψ := psiMap d p₀ q₀
  have hψy₂ (c : CurveRing) : ψ (c * y₂) = 0 := by
    rw [psiMap_apply]
    have hcU : branchU (c * y₂) = X ^ (d - 1) * (p * branchU c) := by rw [map_mul, hU]; ring
    have hcV : branchV (c * y₂) = X ^ (d - 1) * (q * branchV c) := by rw [map_mul, hV]; ring
    rw [hcU, hcV]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · show coeff (i : ℕ) (X ^ (d - 1) * (p * branchU c)) = 0
      have := i.2
      rw [coeff_X_pow_mul']; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    · show coeff ((i : ℕ) + 1) (X ^ (d - 1) * (q * branchV c)) = 0
      have := i.2
      rw [coeff_X_pow_mul']; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    · change _ - _ = 0
      rw [coeff_X_pow_mul', coeff_X_pow_mul']
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
        constantCoeff_branchU_eq_branchV c]
      ring
  have hker : ψ.ker = (Ideal.span {y₁, y₂} ⊔ Ideal.span {(3 : CurveRing)}).toAddSubgroup := by
    ext f
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hf
      rw [psiMap_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at hf
      obtain ⟨h₁, h₂, h₃⟩ := hf
      have hc0 : constantCoeff (branchV f) = 0 := by
        rw [← constantCoeff_branchU_eq_branchV, ← coeff_zero_eq_constantCoeff_apply]
        exact congrFun h₁ ⟨0, by omega⟩
      obtain ⟨A, hA⟩ : (X : (ZMod 3)⟦X⟧) ^ (d - 1) ∣ branchU f :=
        X_pow_dvd_iff.2 fun m hm => congrFun h₁ ⟨m, hm⟩
      obtain ⟨B, hB⟩ : (X : (ZMod 3)⟦X⟧) ^ (d - 1) ∣ branchV f := by
        refine X_pow_dvd_iff.2 fun m hm => ?_
        rcases m with _ | m
        · rw [coeff_zero_eq_constantCoeff_apply]; exact hc0
        · exact congrFun h₂ ⟨m, by omega⟩
      have hAB : q₀ * constantCoeff A = p₀ * constantCoeff B := by
        have := sub_eq_zero.1 h₃
        rw [hA, hB, coeff_X_pow_mul', coeff_X_pow_mul'] at this
        simp only [le_refl, ↓reduceIte, Nat.sub_self] at this
        rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
      obtain ⟨c, hcU, hcV⟩ := exists_branch_eq (A * p⁻¹) (B * q⁻¹) (by
        rw [map_mul, map_mul, constantCoeff_inv, constantCoeff_inv, ← div_eq_mul_inv,
          ← div_eq_mul_inv, div_eq_div_iff hp hq]
        linear_combination hAB)
      obtain ⟨w, hw⟩ := (branchU_eq_zero_and_branchV_eq_zero_iff (f - c * y₂)).1
        ⟨by rw [map_sub, map_mul, hcU, hU, hA]
            linear_combination (-(X ^ (d - 1) * A)) * PowerSeries.inv_mul_cancel _ hp,
         by rw [map_sub, map_mul, hcV, hV, hB]
            linear_combination (-(X ^ (d - 1) * B)) * PowerSeries.inv_mul_cancel _ hq⟩
      rw [show f = c * y₂ + 3 * w by linear_combination hw]
      exact Submodule.add_mem _
        (Ideal.mem_sup_left (Ideal.mem_span_pair.2 ⟨0, c, by ring⟩))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨w, by ring⟩))
    · intro hf
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.1 hf
      obtain ⟨c₁, c₂, rfl⟩ := Ideal.mem_span_pair.1 hi
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hj
      rw [map_add, map_add, hψy₂, add_zero]
      rw [psiMap_eq_zero_of_dvd (by omega) p₀ q₀ (by rw [map_mul]; exact Dvd.dvd.mul_left hU₁ _)
        (by rw [map_mul]; exact Dvd.dvd.mul_left hV₁ _),
        psiMap_eq_zero_of_dvd (by omega) p₀ q₀
          (by rw [map_mul, map_ofNat, three_eq_zero_series, mul_zero]; exact dvd_zero _)
          (by rw [map_mul, map_ofNat, three_eq_zero_series, mul_zero]; exact dvd_zero _), add_zero]
  have hsurj : Function.Surjective ψ := by
    rintro ⟨α, β, γ⟩
    let P : (ZMod 3)⟦X⟧ := PowerSeries.mk fun n =>
      if h : n < d - 1 then α ⟨n, h⟩ else if n = d - 1 then γ * q₀⁻¹ else 0
    let Q : (ZMod 3)⟦X⟧ := PowerSeries.mk fun n =>
      if hn : n = 0 then α ⟨0, by omega⟩ else if h : n < d - 1 then β ⟨n - 1, by omega⟩ else 0
    obtain ⟨f, hfU, hfV⟩ := exists_branch_eq P Q (by
      simp only [P, Q, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simp [show 0 < d - 1 by omega])
    refine ⟨f, ?_⟩
    rw [psiMap_apply, hfU, hfV]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · simp [P, coeff_mk, i.2]
    · have : (i : ℕ) + 1 < d - 1 := by omega
      simp [Q, coeff_mk, this]
    · simp only [P, Q, coeff_mk, lt_irrefl, ↓reduceDIte, ↓reduceIte,
        show d - 1 ≠ 0 by omega]
      rw [mul_zero, sub_zero, mul_comm γ, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top,
    Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
    Nat.card_fin, ← pow_succ, ← pow_add]
  congr 1; omega

/-! ### The count of a level step -/

theorem branchOrder_lt_succ (a : ℕ) : branchOrder a < branchOrder (a + 1) := by
  unfold branchOrder
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h₁ : (k + k + 1) / 2 = k := by omega
    have h₂ : (k + k) / 2 = k := by omega
    simp only [Nat.even_add_one, show Even (k + k) from ⟨k, rfl⟩, not_true_eq_false,
      ↓reduceIte, h₁, h₂]
    have := Nat.one_le_pow k 3 (by norm_num)
    omega
  · have h₁ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h₂ : (2 * k + 1) / 2 = k := by omega
    have hodd : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.2 ⟨k, rfl⟩
    have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    simp only [hodd, heven, ↓reduceIte, h₁, h₂, pow_succ]
    have := Nat.one_le_pow k 3 (by norm_num)
    omega

theorem two_le_branchOrder {a : ℕ} (ha : 1 ≤ a) : 2 ≤ branchOrder a :=
  le_trans (by decide) (branchOrder_mono ha)

/-- `x̄p(π^a(2, −1))` has order at least `d_(a+1) − 1` on both branches. -/
theorem dvd_branch_xp_two_neg_one (a : ℕ) :
    (X : (ZMod 3)⟦X⟧) ^ (branchOrder (a + 1) - 1) ∣ branchU (xp (mulPiPow a (2, -1))) ∧
      (X : (ZMod 3)⟦X⟧) ^ (branchOrder (a + 1) - 1) ∣ branchV (xp (mulPiPow a (2, -1))) := by
  have h₁ : mulPiPow a (2, -1) ≠ 0 := fun h =>
    by have := mulPiPow_injective a (h.trans (map_zero _).symm); simp at this
  have hv := eisensteinVal_mulPiPow a (e := (2, -1)) (by simp)
  rw [eisensteinVal_two_neg_one, add_comm] at hv
  obtain ⟨p, q, -, -, hU, hV⟩ := branch_xp h₁
  rw [hv] at hU hV
  exact ⟨⟨p, hU⟩, ⟨q, hV⟩⟩

/-- `I'_b = I'_(b+1) : 3` (D). -/
theorem mem_idealOf_level_iff {b : ℕ} (hb : 1 ≤ b) (y : CurveRing) :
    y ∈ idealOf (level b) ↔ 3 * y ∈ idealOf (level (b + 1)) := by
  rw [← (colon_three_idealOf_level b hb).2, Submodule.mem_colon]
  constructor
  · intro h; simpa [smul_eq_mul, mul_comm] using h 3 rfl
  · intro h s hs; rw [Set.mem_singleton_iff.1 hs]; simpa [smul_eq_mul, mul_comm] using h

/-- **N1**: `[I'_b : I'_(b+1)] = 3^(2 d_(b+1) − 2)` for the ideals of the levels. -/
theorem relIndex_idealOf_level_succ {b : ℕ} (hb : 1 ≤ b) :
    (idealOf (level (b + 1))).toAddSubgroup.relIndex (idealOf (level b)).toAddSubgroup =
      3 ^ (2 * branchOrder (b + 1) - 2) := by
  set d := branchOrder (b + 1)
  have hd : 2 ≤ d := two_le_branchOrder (by omega)
  -- `|𝔹/(I'_(b+1) + 3𝔹)|` by the branches, at the basis `π^(b+1)(2, −1), π^(b+1)(1, 0)`.
  have hcount : (idealOf (level (b + 1)) ⊔ Ideal.span {(3 : CurveRing)}).toAddSubgroup.index =
      3 ^ (2 * d - 2) := by
    obtain ⟨p, q, -, -, hU, hV, hp, hq, -, -⟩ := branch_xp_level (b + 1)
    obtain ⟨hU₁, hV₁⟩ := dvd_branch_xp_two_neg_one (b + 1)
    have hlt := branchOrder_lt_succ (b + 1)
    have hle : d ≤ branchOrder (b + 1 + 1) - 1 := by omega
    rw [level_eq, idealOf_closure_pair]
    exact index_span_pair_sup_three hd hp hq hU hV
      (dvd_trans (pow_dvd_pow X hle) hU₁) (dvd_trans (pow_dvd_pow X hle) hV₁)
  have hJ := mem_idealOf_level_iff hb
  have hfin : (idealOf (level (b + 1))).toAddSubgroup.index ≠ 0 := by
    obtain ⟨c, hc⟩ := exists_three_pow_mem_idealOf (three_pow_smul_mem_level (b + 1))
    exact index_ne_zero_of_pow_mem _ 3 hc (by rw [hcount]; positivity)
  rw [relIndex_eq_index_sup_of_colon 3 hJ hfin, hcount]

theorem zSpan_eq_map (p q : CurveRing) :
    zSpan p q = (Ideal.span {p, q}).toAddSubgroup.map (AddMonoidHom.mulLeft z) := rfl

theorem mulLeft_z_injective : Function.Injective (AddMonoidHom.mulLeft (z : CurveRing)) :=
  fun _ _ h => mul_left_cancel₀ z_ne_zero h

/-- **T3, the count**: the step `I_(b+1) M ⊂ I_b M` has index `3^(2 d_(b+1) − 1)`, `b ≥ 1`. -/
theorem relIndex_levelSub_v_succ {b : ℕ} (hb : 1 ≤ b) :
    (levelSub v (level (b + 1))).relIndex (levelSub v (level b)) =
      3 ^ (2 * branchOrder (b + 1) - 1) := by
  set x₁ := xp (mulPiPow b (1, 0))
  set x₂ := xp (mulPiPow b (2, -1))
  set y := xp (3 • mulPiPow b (1, 0))
  have hA : levelSub v (level b) = pairSub v x₂ x₁ := by
    rw [level_eq, levelSub_closure_pair]
  have hA' : levelSub v (level (b + 1)) = pairSub v x₂ y := by
    rw [level_succ_eq, levelSub_closure_pair]
  have hJ : idealOf (level b) = Ideal.span {x₂, x₁} := by rw [level_eq, idealOf_closure_pair]
  have hJ' : idealOf (level (b + 1)) = Ideal.span {x₂, y} := by
    rw [level_succ_eq, idealOf_closure_pair]
  -- the step of the `z`-multiples of the ideals
  have hB : (zSpan x₂ y).relIndex (zSpan x₂ x₁) = 3 ^ (2 * branchOrder (b + 1) - 2) := by
    rw [zSpan_eq_map, zSpan_eq_map, AddSubgroup.relIndex_map_map_of_injective _ _
      mulLeft_z_injective, ← hJ, ← hJ']
    exact relIndex_idealOf_level_succ hb
  have hBle : zSpan x₂ y ≤ zSpan x₂ x₁ := by
    rw [zSpan_eq_map, zSpan_eq_map, ← hJ, ← hJ']
    refine AddSubgroup.map_mono fun w hw => ?_
    exact (mem_idealOf_level_iff hb w).2 (Ideal.mul_mem_left _ _ hw)
  -- the pairs
  have hk : (pairSub v x₂ x₁).relIndex (zSpan x₂ x₁) = (kSet x₂ x₁).index :=
    relIndex_pairSub_zSpan _ _
  have hk' : (pairSub v x₂ y).relIndex (zSpan x₂ y) = (kSet x₂ x₁).index * 3 := by
    rw [relIndex_pairSub_zSpan, kSet_succ_eq_map hb,
      AddSubgroup.index_map_of_injective _ triple₁_injective, index_range_triple₁]
  have hk0 := kSet_index_ne_zero hb
  have hle : pairSub v x₂ y ≤ pairSub v x₂ x₁ := by
    rw [← hA, ← hA']; exact levelSub_mono v (level_succ_le b)
  have e₁ := AddSubgroup.relIndex_mul_relIndex _ _ _ hle (pairSub_le_zSpan x₂ x₁)
  have e₂ := AddSubgroup.relIndex_mul_relIndex _ _ _ (pairSub_le_zSpan x₂ y) hBle
  rw [hA, hA']
  rw [← e₂, hk, hk', hB] at e₁
  have hd : 2 ≤ branchOrder (b + 1) := two_le_branchOrder (by omega)
  have h3 : 3 ^ (2 * branchOrder (b + 1) - 1) = 3 * 3 ^ (2 * branchOrder (b + 1) - 2) := by
    rw [← pow_succ']; congr 1; omega
  rw [h3]
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk0) ?_
  rw [e₁]; ring

/-- The elements of a quotient group, counted in the group: `|S| = [A' : S̃]` for `S̃` the
preimage of `S`. -/
theorem _root_.AddSubgroup.card_eq_relIndex_comap {G : Type*} [AddCommGroup G] (A' : AddSubgroup G)
    (S : AddSubgroup (G ⧸ A')) :
    Nat.card S = A'.relIndex (S.comap (QuotientAddGroup.mk' A')) := by
  have h := AddSubgroup.relIndex_comap (H := (⊥ : AddSubgroup (G ⧸ A')))
    (QuotientAddGroup.mk' A') (S.comap (QuotientAddGroup.mk' A'))
  rw [AddSubgroup.map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective A'),
    AddSubgroup.relIndex_bot_left] at h
  rw [← h]
  congr 1
  ext x
  simp

/-- **T3, the colon**: for `b ≥ 1`, `3w ∈ I_(b+1) M` only for `w ∈ I_b M` (`w ∈ M`). -/
theorem mem_levelSub_v_of_three_mul {b : ℕ} (hb : 1 ≤ b) {w : CurveRing} (hwM : w ∈ lineSub v)
    (h3 : 3 * w ∈ levelSub v (level (b + 1))) : w ∈ levelSub v (level b) := by
  set G := lineSub v
  set A := (levelSub v (level b)).addSubgroupOf G
  set A' := (levelSub v (level (b + 1))).addSubgroupOf G
  have hA'A : A' ≤ A := addSubgroupOf_levelSub_mono v (level_succ_le b)
  set T := (AddSubgroup.torsionBy (G ⧸ A') ((3 ^ 1 : ℕ) : ℤ)).comap (QuotientAddGroup.mk' A')
  have hmemT (x : G) : x ∈ T ↔ (3 : ℕ) • x ∈ A' := by
    change (x : G ⧸ A') ∈ AddSubgroup.torsionBy (G ⧸ A') ((3 ^ 1 : ℕ) : ℤ) ↔ _
    rw [pow_one, AddSubgroup.torsionBy.nsmul_iff, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hAT : A ≤ T := by
    intro x hx
    rw [hmemT]
    have := three_mul_mem_levelSub_succ hb (step_level_modules hb).1
      (AddSubgroup.mem_addSubgroupOf.1 hx)
    exact AddSubgroup.mem_addSubgroupOf.2 (by simpa [nsmul_eq_mul] using this)
  have hcard : A'.relIndex T = 3 ^ (2 * branchOrder (b + 1) - 1) := by
    rw [← AddSubgroup.card_eq_relIndex_comap, card_torsionBy_three_quot_v]
  have hstep : A'.relIndex A = 3 ^ (2 * branchOrder (b + 1) - 1) := by
    rw [AddSubgroup.relIndex_addSubgroupOf (levelSub_le_lineSub v _)]
    exact relIndex_levelSub_v_succ hb
  have e := AddSubgroup.relIndex_mul_relIndex _ _ _ hA'A hAT
  rw [hstep, hcard] at e
  have h1 : A.relIndex T = 1 := by
    have := e.trans (mul_one _).symm
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hTA := AddSubgroup.relIndex_eq_one.1 h1
  have hx : (⟨w, hwM⟩ : G) ∈ T := by
    rw [hmemT]
    exact AddSubgroup.mem_addSubgroupOf.2 (by simpa [nsmul_eq_mul] using h3)
  exact AddSubgroup.mem_addSubgroupOf.1 (hTA hx)

/-- **T3**: the level step `Q_(b+1)(M) → Q_b(M)`, `b ≥ 1`, has kernel the 3-torsion. -/
theorem ker_quotientMap_level_v {b : ℕ} (hb : 1 ≤ b) :
    (AddSubgroup.quotientMap (addSubgroupOf_levelSub_mono v (level_succ_le b))).ker =
      AddSubgroup.torsionBy (Quot v (level (b + 1))) ((3 : ℕ) : ℤ) := by
  refine AddSubgroup.ker_map_eq_torsionBy _ (fun x hx => ?_) (fun x hx => ?_)
  · have := three_mul_mem_levelSub_succ hb (step_level_modules hb).1
      (AddSubgroup.mem_addSubgroupOf.1 hx)
    exact AddSubgroup.mem_addSubgroupOf.2 (by simpa [nsmul_eq_mul] using this)
  · refine AddSubgroup.mem_addSubgroupOf.2 (mem_levelSub_v_of_three_mul hb x.2 ?_)
    simpa [nsmul_eq_mul] using AddSubgroup.mem_addSubgroupOf.1 hx

end CurveRing

end Sandpile
