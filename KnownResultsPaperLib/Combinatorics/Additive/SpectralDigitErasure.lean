module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigitBlocks
public import KnownResults.Analysis.Matrix.EqualProjections

/-!
# Erasing the base-`p` levels of a spectral pair

With the notation of `SpectralDigits.lean`, let `k = p ^ v * c` with `p` odd, `p ∤ c` and `b < p c`,
and let `j` be the smallest level of the columns; `i = n + 2 - j` is then a level of the rows.

1. *Equal children* (`mul_Qj_eq_of_isLeast`). For two rows that agree modulo `p ^ i`, the sums of
   `χ((x - x') y)` over the `p` classes modulo `p ^ j` in a class of columns modulo `p ^ (j - 1)` are
   equal. On the rows of a class modulo `p ^ (i - 1)`, these sums form `p` matrices; the blocks where
   the rows agree modulo `p ^ i` satisfy the hypotheses of `EqualProjections.eq_of_sum_le`.
2. *Selection* (`rowOrth_kept`). Keep the columns whose digit at the place `j` is `0`, and in each
   class of rows modulo `p ^ (i - 1)` one class modulo `p ^ i`, any one. The pair left has size
   `k / p`, its rows are orthogonal with the same values `z`, `x`, `w`, `y`, and the columns have
   lost the level `j` and no other (`pl_kept_subset`).
3. *Induction on `v`* (`exists_isSpectralPair`). After `v` steps the size is `c`, prime to `p`, and
   the pair is one of `ℤ/b` (`isSpectralPair_image`). The columns left depend on the columns only.
   Two rows whose difference in `z` does not have the order of a level can both be kept.

**Source.** A. Uyar, *Fuglede's conjecture on cyclic groups of orders p^n m and p^n q^a m*,
preprint (not refereed), doi:10.5281/zenodo.25109611, Lemma 5 p. 6 (equal children),
Lemma 6 p. 7 (erasure) and Proposition 7 pp. 7-8 (two rows that a common complement could collide
on). He compresses the digits after each erasure; here the coordinates do not change.
-/

@[expose] public section

namespace TilingCanons

open ZMod

namespace Digits

open UnusedPrime UnusedPrimePow LevelMatching

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime] [NeZero b] {A : Finset ι} {B : Finset κ}
  {x : ι → ZMod b} {y : κ → ZMod b} {z : ι → ZMod (p ^ (n + 1))} {w : κ → ZMod (p ^ (n + 1))}

/-! ### Equal children at the smallest level -/

section MatrixPart

open Matrix

open scoped ComplexOrder

private theorem re_star_dotProduct_self {l : Type*} [Fintype l] (u : l → ℂ) :
    RCLike.re (star u ⬝ᵥ u) = ∑ i, ‖u i‖ ^ 2 := by
  simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  norm_cast

variable {v c : ℕ}

/-- **Equal children.** Let `j` be the smallest level of the columns. For two rows that agree modulo
`p ^ (n + 2 - j)`, the sums over the classes modulo `p ^ j` of the columns are equal within a class
modulo `p ^ (j - 1)`. -/
theorem mul_Qj_eq_of_isLeast (hrow : RowOrth A B x y (n + 1) z w) (hA : A.card = p ^ v * c)
    (hB : B.card = p ^ v * c) (hc : ¬ p ∣ c) (hb : b < p * c) (hp2 : p ≠ 2) {j : ℕ}
    (hj : j ∈ pl B w) (hmin : ∀ j' ∈ pl B w, j ≤ j') {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (hz : (z a).val % p ^ (n + 1 - j + 1) = (z a').val % p ^ (n + 1 - j + 1))
    (w₀ : ZMod (p ^ (n + 1))) :
    (p : ℂ) * Qj B x y w j w₀ a a' = Qj B x y w (j - 1) w₀ a a' := by
  classical
  have hAB : A.card = B.card := hA.trans hB.symm
  have hcol := rowOrth_swap hAB hrow
  have hA0 := card_pos_of_eq hp.out.pos hc hA
  have hB0 := card_pos_of_eq hp.out.pos hc hB
  have hiA := mem_pl_of_isLeast hrow hA hB hc hb hj hmin
  have hcJ := card_pl hrow hA hB hc hb
  have hcI := card_pl hcol hB hA hc hb
  obtain ⟨⟨hj1, hjn⟩, -⟩ := mem_pl.1 hj
  set S := cl A z (n + 1 - j) (z a)
  have haS : a ∈ S := mem_cl.2 ⟨ha, rfl⟩
  have ha'S : a' ∈ S := mem_cl_down (Nat.le_succ _) hz.symm ha' haS
  have hSA : ∀ i : S, (i : ι) ∈ A := fun i => (mem_cl.1 i.2).1
  have hT : 3 ≤ (Finset.range p).card := by
    have := hp.out.two_le
    simp only [Finset.card_range]
    lia
  let D : ℕ → Matrix S S ℂ := fun s => block B x y z w j S (child j w₀ s)
  have hsum : ∀ v : S → ℂ, RCLike.re (star v ⬝ᵥ ((∑ s ∈ Finset.range p, D s) *ᵥ v)) ≤
      (A.card : ℝ) * RCLike.re (star v ⬝ᵥ v) := fun v => by
    have h := (RCLike.nonneg_iff.1 ((posSemidef_sub_sum_block hrow hAB hA0.ne' hj1 hjn (z a)
      w₀).dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, map_sub,
      ← Complex.ofReal_natCast, RCLike.re_to_complex, Complex.re_ofReal_mul] at h
    exact sub_nonneg.1 h
  -- `D s < k`: the Fourier bound on each block
  have hv1 : ((pl A z).filter (· ≤ n + 1 - j)).card + 1 ≤ v := by
    rw [← hcI]
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, hiA, by lia⟩)
  have hbk : b * p ^ ((pl A z).filter (· ≤ n + 1 - j)).card < A.card := by
    by_contra! h
    rw [hA] at h
    have := le_of_pow_mul_le hb h
    lia
  have hlt : ∀ s ∈ Finset.range p, ∀ v : S → ℂ, v ≠ 0 →
      RCLike.re (star v ⬝ᵥ (D s *ᵥ v)) < (A.card : ℝ) * RCLike.re (star v ⬝ᵥ v) := by
    intro s _ v hv
    have hpos : 0 < RCLike.re (star v ⬝ᵥ v) :=
      (RCLike.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv)).1
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hbk) hpos)
    set W := blockRoot B x y z w j S (child j w₀ s) with hW
    let g : S → Fin (p ^ (n + 1)) := fun i =>
      ⟨(z i).val % p ^ (n + 1 - j + 1), (Nat.mod_le _ _).trans_lt (z i).val_lt⟩
    rw [show D s = W * Wᴴ from block_eq_mul j S _, ← mulVec_mulVec, dotProduct_mulVec,
      show star v ᵥ* W = star (Wᴴ *ᵥ v) by rw [star_mulVec, conjTranspose_conjTranspose],
      re_star_dotProduct_self, re_star_dotProduct_self, Fintype.sum_prod_type_right,
      ← Finset.sum_fiberwise Finset.univ (fun i : S => g i), Finset.mul_sum]
    refine Finset.sum_le_sum fun g₀ _ => ?_
    have h := sum_norm_sq_le (cl B w j (child j w₀ s)) (Finset.univ.filter fun i : S => g i = g₀) y
      (fun i : S => -x i) (MB := 1)
      (fun s' => card_filter_x_le hcol hA0.ne' hjn (child j w₀ s) s')
      (fun s' => Finset.card_le_one.2 fun i hi i' hi' => by_contra fun hii => ?_) v
    · rw [Nat.cast_one, mul_one, ← Finset.sum_coe_sort] at h
      push_cast at h ⊢
      refine le_of_eq_of_le (Finset.sum_congr rfl fun β _ => ?_) h
      rw [mulVec, dotProduct, Finset.sum_filter]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hW, blockRoot, conjTranspose_apply, Matrix.of_apply, RCLike.star_def, g, Fin.ext_iff]
      split_ifs
      · rw [← AddChar.map_neg_eq_conj, mul_neg, mul_comm (x i)]
      · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      obtain ⟨d, hd, hdo⟩ := exists_level_of_x_eq hrow hB0.ne' (hSA i) (hSA i')
        (fun h => hii (Subtype.ext h)) (neg_injective (hi.2.trans hi'.2.symm))
      have h1 := hdo.pow_dvd_iff.1 ((mod_eq_iff (by lia) _ _).1
        (congrArg Fin.val (hi.1.trans hi'.1.symm)))
      have h2 := hmin d hd
      have h3 := hdo.2.1
      lia
  have hmod : ∀ s ∈ Finset.range p, (child j w₀ s).val % p ^ (j - 1) = w₀.val % p ^ (j - 1) :=
    fun s hs => child_mod hj1 hjn w₀ (Finset.mem_range.1 hs)
  have heq := EqualProjections.eq_of_sum_le (Finset.range p) hT D _
    (fun s _ => (posSemidef_block j S _).isHermitian)
    (fun s hs => by
      rw [Complex.ofReal_natCast]
      exact card_smul_block_sub hrow hAB hj1 hjn (z a) (hmod s hs)) hsum hlt
  -- the class of `w₀` modulo `p ^ j` is one of the children
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_cl_eq_child hj1 hjn w₀
  rw [Qj_congr hs₀'.symm, show Qj B x y w (j - 1) w₀ a a' = _ from
      (sum_child hj1 hjn (cc x y a a') w₀).symm,
    Finset.sum_congr rfl fun s hs => show _ = Qj B x y w j (child j w₀ s₀) a a' from by
      have := congrFun (congrFun (heq s hs s₀ (Finset.mem_range.2 hs₀)) ⟨a, haS⟩) ⟨a', ha'S⟩
      simp only [D, block, Matrix.of_apply, hz, ite_true] at this
      exact this,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end MatrixPart

/-! ### Selecting at one level -/

section Selection

/-- Keep, in each class `r` modulo `p ^ (i - 1)`, the class `σ r` modulo `p ^ i`. -/
def kept (A : Finset ι) (z : ι → ZMod (p ^ (n + 1))) (i : ℕ) (σ : ℕ → ℕ) : Finset ι :=
  A.filter fun a => (z a).val % p ^ i = σ ((z a).val % p ^ (i - 1))

/-- `σ` chooses in each class modulo `p ^ (i - 1)` a class modulo `p ^ i`. -/
def IsChoice (p i : ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ r < p ^ (i - 1), σ r < p ^ i ∧ σ r % p ^ (i - 1) = r

theorem isChoice_id (i : ℕ) : IsChoice p i id := fun _ hr =>
  ⟨hr.trans_le (Nat.pow_le_pow_right hp.out.pos (Nat.sub_le _ _)), Nat.mod_eq_of_lt hr⟩

/-- When the classes modulo `p ^ i` in a class modulo `p ^ (i - 1)` have equal sums, the elements
kept have one `p`-th of the sum. -/
theorem mul_sum_kept {i : ℕ} (hin : i ≤ n + 1) {σ : ℕ → ℕ} (hσ : IsChoice p i σ) {f : ι → ℂ}
    (h : ∀ a ∈ A, ∀ t, (z a).val % p ^ (i - 1) = t.val % p ^ (i - 1) →
      (p : ℂ) * ∑ a ∈ cl A z i t, f a = ∑ a ∈ cl A z (i - 1) t, f a) :
    (p : ℂ) * ∑ a ∈ kept A z i σ, f a = ∑ a ∈ A, f a := by
  classical
  have hpp : 0 < p ^ (i - 1) := pow_pos hp.out.pos _
  have hm : ∀ a ∈ A, (z a).val % p ^ (i - 1) ∈ A.image fun a => (z a).val % p ^ (i - 1) :=
    fun a ha => Finset.mem_image_of_mem _ ha
  rw [← Finset.sum_fiberwise_of_maps_to hm, ← Finset.sum_fiberwise_of_maps_to (s := kept A z i σ)
    fun a ha => hm a (Finset.mem_filter.1 ha).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨h1, h2⟩ := hσ _ (Nat.mod_lt (z a₀).val hpp)
  set r := (z a₀).val % p ^ (i - 1)
  have hv : ((σ r : ℕ) : ZMod (p ^ (n + 1))).val = σ r :=
    ZMod.val_natCast_of_lt (h1.trans_le (Nat.pow_le_pow_right hp.out.pos hin))
  have h3 := h a₀ ha₀ ((σ r : ℕ) : ZMod (p ^ (n + 1))) (by rw [hv, h2])
  convert h3 using 2
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [kept, cl, Finset.mem_filter, hv, Nat.mod_eq_of_lt h1]
    refine ⟨fun ⟨⟨h4, h5⟩, h6⟩ => ⟨h4, by rw [h5, h6]⟩, fun ⟨h4, h5⟩ => ?_⟩
    have h6 : (z a).val % p ^ (i - 1) = r := by
      have := congrArg (· % p ^ (i - 1)) h5
      simpa only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.sub_le i 1)), h2] using this
    exact ⟨⟨h4, by rw [h5, h6]⟩, h6⟩
  · ext a
    simp only [cl, Finset.mem_filter, hv, h2]

theorem mul_card_kept {i : ℕ} (hi : i ∈ pl A z) {σ : ℕ → ℕ} (hσ : IsChoice p i σ) :
    p * (kept A z i σ).card = A.card := by
  obtain ⟨⟨hi1, hin⟩, hP⟩ := mem_pl.1 hi
  have h := mul_sum_kept (f := fun _ => 1) hin hσ fun a _ t _ => by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hP.mul_card hi1 hin t
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

variable {v c : ℕ}

/-- **Erasing a matched level.** Let `j` be the smallest level of the columns. Keep the columns with
base-`p` digit `0` at that place, and in each class of rows modulo `p ^ (n + 1 - j)` one class modulo
`p ^ (n + 2 - j)`: the rows left are orthogonal over the columns left. -/
theorem rowOrth_kept (hrow : RowOrth A B x y (n + 1) z w) (hA : A.card = p ^ v * c)
    (hB : B.card = p ^ v * c) (hc : ¬ p ∣ c) (hb : b < p * c) (hp2 : p ≠ 2) {j : ℕ}
    (hj : j ∈ pl B w) (hmin : ∀ j' ∈ pl B w, j ≤ j') (σ : ℕ → ℕ) :
    RowOrth (kept A z (n + 1 - j + 1) σ) (kept B w j id) x y (n + 1) z w := by
  classical
  obtain ⟨⟨hj1, hjn⟩, -⟩ := mem_pl.1 hj
  intro u hu a ha a' ha' haa
  obtain ⟨haA, haσ⟩ := Finset.mem_filter.1 ha
  obtain ⟨ha'A, ha'σ⟩ := Finset.mem_filter.1 ha'
  rw [Nat.add_sub_cancel] at haσ ha'σ
  by_cases hcl : (z a).val % p ^ (n + 1 - j) = (z a').val % p ^ (n + 1 - j)
  · -- one class: equal children
    have hz : (z a).val % p ^ (n + 1 - j + 1) = (z a').val % p ^ (n + 1 - j + 1) := by
      rw [haσ, ha'σ, hcl]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    refine (mul_eq_zero.1 ?_).resolve_left hp0
    rw [mul_sum_kept hjn (isChoice_id j) fun β _ t _ => ?_]
    · exact hrow u hu a haA a' ha'A haa
    have hphase : ∀ β ∈ cl B w (j - 1) t,
        stdAddChar ((u : ZMod (p ^ (n + 1))) * (z a - z a') * w β) * cc x y a a' β =
          stdAddChar ((u : ZMod (p ^ (n + 1))) * (z a - z a') * t) * cc x y a a' β := fun β hβ => by
      have h1 := mul_eq_zero_of_pow_dvd (h := n + 1 - j + 1) (by lia)
        ((mod_eq_iff (by lia) _ _).1 hz) (t := w β - t) (by
          rw [show n + 1 - (n + 1 - j + 1) = j - 1 by lia]
          exact (mod_eq_iff (by lia) _ _).1 (mem_cl.1 hβ).2)
      congr 2
      linear_combination (u : ZMod (p ^ (n + 1))) * h1
    have hsub : cl B w j t ⊆ cl B w (j - 1) t := fun β hβ => by
      have := congrArg (· % p ^ (j - 1)) (mem_cl.1 hβ).2
      simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.sub_le j 1))] at this
      exact mem_cl.2 ⟨(mem_cl.1 hβ).1, this⟩
    rw [Finset.sum_congr rfl hphase, Finset.sum_congr rfl fun β hβ => hphase β (hsub hβ),
      ← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
    congr 1
    exact mul_Qj_eq_of_isLeast hrow hA hB hc hb hp2 hj hmin haA ha'A hz t
  · -- two classes: the columns kept are a union of classes modulo `p ^ j`
    have h := sum_twist_filter_eq_zero hrow haA ha'A (Nat.sub_le (n + 1) j) hcl hu
      (fun β => (w β).val % p ^ j = id ((w β).val % p ^ (j - 1))) fun β β' hβ => by
        rw [Nat.sub_sub_self hjn] at hβ
        have h1 := congrArg (· % p ^ (j - 1)) hβ
        simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.sub_le j 1))] at h1
        rw [hβ, h1]
    simpa only [mul_assoc, kept] using h

/-- The columns kept have the levels of the columns, without the smallest. -/
theorem pl_kept_subset {j : ℕ} (hj : j ∈ pl B w) (hmin : ∀ j' ∈ pl B w, j ≤ j')
    (hcJ : (pl B w).card = v + 1) (hB : (kept B w j id).card = p ^ v * c) (hc : ¬ p ∣ c) :
    pl (kept B w j id) w ⊆ pl B w := by
  classical
  have hsub : (pl B w).erase j ⊆ pl (kept B w j id) w := fun d hd => by
    obtain ⟨hdj, hd⟩ := Finset.mem_erase.1 hd
    obtain ⟨⟨hd1, hdn⟩, hP⟩ := mem_pl.1 hd
    refine mem_pl.2 ⟨⟨hd1, hdn⟩, hP.filter hd1 hdn _ fun β β' hβ => ?_⟩
    have hle : j ≤ d - 1 := by have := hmin d hd; lia
    have h1 := congrArg (· % p ^ j) hβ
    have h2 := congrArg (· % p ^ (j - 1)) hβ
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hle)] at h1
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p ((Nat.sub_le j 1).trans hle))] at h2
    rw [h1, h2]
  have hle := card_pl_le (z := w) (hB ▸ not_pow_succ_dvd (v := v) hc)
  rw [← Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hj, hcJ]; exact hle)]
  exact Finset.erase_subset _ _

end Selection

/-! ### Erasing all the levels -/

section Induction

/-- When `p` does not divide the size: the values of `x` on the rows are distinct, and they form a
spectral pair in `ℤ/b` with the values of `y` on the columns (Lemma 1 of
`SpectralUnusedPrimePower.lean`). -/
theorem isSpectralPair_image {m : ℕ} {z : ι → ZMod (p ^ m)} {w : κ → ZMod (p ^ m)} (hp2 : p ≠ 2)
    (hcard : A.card = B.card) (hc : ¬ p ∣ A.card) (hrow : RowOrth A B x y m z w) :
    Set.InjOn x A ∧ ZMod.IsSpectralPair (A.image x) (B.image y) := by
  classical
  have hA0 : A.card ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have hsumA := sum_cc_eq_zero hp2 hc hcard m z w hrow
  have hsumB := sum_cc_eq_zero hp2 (hcard ▸ hc) hcard.symm m w z (rowOrth_swap hcard hrow)
  have hinjA : Set.InjOn x A := by
    intro a ha a' ha' hxx
    by_contra haa
    have h := hsumA a ha a' ha' haa
    simp only [cc, hxx, sub_self, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_eq_zero, ← hcard] at h
    exact hA0 h
  have hinjB : Set.InjOn y B := by
    intro β hβ β' hβ' hyy
    by_contra hbb
    have h := hsumB β hβ β' hβ' hbb
    simp only [cc, hyy, sub_self, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h
    exact hA0 h
  refine ⟨hinjA, ZMod.isSpectralPair_iff.2 ⟨?_, ?_⟩⟩
  · rw [Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB, hcard]
  · intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hl₁
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.1 hl₂
    have hbb : β ≠ β' := fun h => hne (by rw [h])
    rw [Finset.sum_image hinjA, ← hsumB β hβ β' hβ' hbb]
    exact Finset.sum_congr rfl fun a _ => by rw [cc, mul_comm]

/-- **Erasing all the levels.** Some of the columns, chosen without looking at the rows, give a
spectrum `B₀.image y` in `ℤ/b` such that two rows whose difference in `z` is not at a level of the
columns have their values of `x` in one set of `c` elements with this spectrum. -/
theorem exists_isSpectralPair {c : ℕ} (hc : ¬ p ∣ c) (hb : b < p * c) (hp2 : p ≠ 2)
    (x : ι → ZMod b) (y : κ → ZMod b) (z : ι → ZMod (p ^ (n + 1))) (w : κ → ZMod (p ^ (n + 1)))
    (v : ℕ) : ∀ B : Finset κ, B.card = p ^ v * c → ∃ B₀ : Finset κ, ∀ A : Finset ι,
      A.card = p ^ v * c → RowOrth A B x y (n + 1) z w → ∀ a ∈ A, ∀ a' ∈ A,
        (∀ j ∈ pl B w, ¬ HasOrder j (z a - z a')) →
          ∃ X : Finset (ZMod b), X.card = c ∧ x a ∈ X ∧ x a' ∈ X ∧ (x a = x a' → a = a') ∧
            ZMod.IsSpectralPair X (B₀.image y) := by
  classical
  induction v with
  | zero =>
    intro B hB
    refine ⟨B, fun A hA hrow a ha a' ha' _ => ?_⟩
    rw [pow_zero, one_mul] at hA hB
    obtain ⟨hinj, hsp⟩ := isSpectralPair_image hp2 (hA.trans hB.symm) (hA ▸ hc) hrow
    exact ⟨_, by rw [Finset.card_image_of_injOn hinj, hA], Finset.mem_image_of_mem _ ha,
      Finset.mem_image_of_mem _ ha', fun h => hinj ha ha' h, hsp⟩
  | succ v ih =>
    intro B hB
    by_cases hJ : (pl B w).Nonempty
    swap
    · refine ⟨∅, fun A hA hrow => ?_⟩
      have := card_pl hrow hA hB hc hb
      rw [Finset.not_nonempty_iff_eq_empty.1 hJ, Finset.card_empty] at this
      lia
    set j := (pl B w).min' hJ
    have hj : j ∈ pl B w := Finset.min'_mem _ _
    have hmin : ∀ j' ∈ pl B w, j ≤ j' := fun j' hj' => Finset.min'_le _ _ hj'
    have hjn := (mem_pl.1 hj).1.2
    have hdiv : ∀ {m : ℕ}, p * m = p ^ (v + 1) * c → m = p ^ v * c := fun h =>
      Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [h, pow_succ', mul_assoc])
    have hB' := hdiv ((mul_card_kept hj (isChoice_id j)).trans hB)
    obtain ⟨B₀, hB₀⟩ := ih _ hB'
    refine ⟨B₀, fun A hA hrow a ha a' ha' hord => ?_⟩
    set i := n + 1 - j + 1
    have hi : i ∈ pl A z := mem_pl_of_isLeast hrow hA hB hc hb hj hmin
    -- the two rows can be kept together
    have hsame : (z a).val % p ^ (i - 1) = (z a').val % p ^ (i - 1) →
        (z a).val % p ^ i = (z a').val % p ^ i := fun h => by
      by_contra hne
      have hzz : z a - z a' ≠ 0 := fun h0 => hne (by rw [sub_eq_zero.1 h0])
      obtain ⟨d, hd⟩ := exists_hasOrder hzz
      have h1 := hd.pow_dvd_iff.1 ((mod_eq_iff (by lia) _ _).1 h)
      have h2 : ¬ i ≤ n + 1 - d := fun h => hne ((mod_eq_iff (by lia) _ _).2 (hd.pow_dvd_iff.2 h))
      have hdj : d = j := by have := hd.2.1; lia
      exact hord j hj (hdj ▸ hd)
    set σ : ℕ → ℕ := fun r => if r = (z a).val % p ^ (i - 1) then (z a).val % p ^ i else
      if r = (z a').val % p ^ (i - 1) then (z a').val % p ^ i else r
    have hσ : IsChoice p i σ := fun r hr => by
      have h1 : ∀ m : ℕ, m % p ^ i < p ^ i ∧ m % p ^ i % p ^ (i - 1) = m % p ^ (i - 1) := fun m =>
        ⟨Nat.mod_lt _ (pow_pos hp.out.pos _),
          Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.sub_le i 1))⟩
      simp only [σ]
      split_ifs with h2 h3
      · exact h2 ▸ h1 _
      · exact h3 ▸ h1 _
      · exact isChoice_id i r hr
    have haK : a ∈ kept A z i σ := Finset.mem_filter.2 ⟨ha, by simp [σ]⟩
    have ha'K : a' ∈ kept A z i σ := by
      refine Finset.mem_filter.2 ⟨ha', ?_⟩
      simp only [σ]
      split_ifs with h2
      · exact (hsame h2.symm).symm
      · rfl
    exact hB₀ _ (hdiv ((mul_card_kept hi hσ).trans hA))
      (rowOrth_kept hrow hA hB hc hb hp2 hj hmin σ) a haK a' ha'K fun d hd =>
        hord d (pl_kept_subset hj hmin (card_pl hrow hA hB hc hb) hB' hc hd)

end Induction

end Digits

end TilingCanons
