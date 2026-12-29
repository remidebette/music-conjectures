module

public import KnownResultsPaperLib.Combinatorics.Additive.SpectralDigits
public import KnownResults.Analysis.Matrix.TraceCongruence

/-!
# The blocks of a spectral pair at a place

With the notation of `SpectralDigits.lean`, fix a place `j` with `1 ≤ j ≤ n + 1`, a class `S` of rows
modulo `p ^ (n + 1 - j)` and a class of columns modulo `p ^ (j - 1)`. The class of columns has `p`
*children*, the classes modulo `p ^ j` in it (`child`), and each child has a matrix on `S`: the sum of
`χ((x - x') y)` over its columns when the two rows agree modulo `p ^ (n + 2 - j)`, and 0 otherwise
(`block`). These matrices are positive semidefinite (`block_eq_mul`), `|A| D - D²` is the same for all
the children (`card_smul_block_sub`), and their sum is at most `|A|` (`posSemidef_sub_sum_block`).

**The child cut** (`dvd_card_mul_card_child`). If `p` is odd and `|A| = c p`, then `c` divides the
product of the sizes of a class of rows modulo `p ^ (n + 2 - j)` and of a class of columns modulo
`p ^ j`: by the three properties the traces of the blocks are congruent modulo `|A|`
(`TraceCongruence.lean`), and the sum over the children is a multiple of `|A|`
(`card_dvd_card_mul_card`).

**Sources.** The matrices and their properties: A. Uyar, *Fuglede's conjecture on cyclic groups of
orders p^n m and p^n q^a m*, preprint (not refereed), doi:10.5281/zenodo.25109611, Lemma 5 p. 6. The
child cut: the Lean project `Er1c0v0/fuglede-cyclic-lean` (`compact/Fuglede/CubicCut.lean`,
`Cofactor.Cubic.child_cut`); the statement is taken from there, and the proof is written on the
matrices of this repository.
-/

@[expose] public section

namespace TilingCanons

open ZMod Matrix

open scoped ComplexOrder

namespace Digits

open UnusedPrime UnusedPrimePow LevelMatching

variable {ι κ : Type*} {p b n : ℕ} [hp : Fact p.Prime]

/-! ### Children -/

section Child

variable {B : Finset κ} {w : κ → ZMod (p ^ (n + 1))} {j : ℕ}

/-- The class number `s` modulo `p ^ j` in the class of `w₀` modulo `p ^ (j - 1)`. -/
def child (j : ℕ) (w₀ : ZMod (p ^ (n + 1))) (s : ℕ) : ZMod (p ^ (n + 1)) :=
  ((w₀.val % p ^ (j - 1) + p ^ (j - 1) * s : ℕ) : ZMod (p ^ (n + 1)))

theorem child_lt (hj1 : 1 ≤ j) (w₀ : ZMod (p ^ (n + 1))) {s : ℕ} (hs : s < p) :
    w₀.val % p ^ (j - 1) + p ^ (j - 1) * s < p ^ j := by
  have h1 := Nat.mod_lt w₀.val (pow_pos hp.out.pos (j - 1))
  have h2 := Nat.mul_le_mul_left (p ^ (j - 1)) (Nat.succ_le_of_lt hs)
  rw [show p ^ j = p ^ (j - 1) * p by rw [← pow_succ]; congr 1; lia]
  rw [Nat.mul_succ] at h2
  lia

theorem val_child (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (w₀ : ZMod (p ^ (n + 1))) {s : ℕ} (hs : s < p) :
    (child j w₀ s).val = w₀.val % p ^ (j - 1) + p ^ (j - 1) * s :=
  ZMod.val_natCast_of_lt ((child_lt hj1 w₀ hs).trans_le (Nat.pow_le_pow_right hp.out.pos hjn))

theorem child_mod (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (w₀ : ZMod (p ^ (n + 1))) {s : ℕ} (hs : s < p) :
    (child j w₀ s).val % p ^ (j - 1) = w₀.val % p ^ (j - 1) := by
  rw [val_child hj1 hjn w₀ hs, Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- A sum over a class, split by its children. -/
theorem sum_child {M : Type*} [AddCommMonoid M] (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (f : κ → M)
    (w₀ : ZMod (p ^ (n + 1))) :
    ∑ s ∈ Finset.range p, ∑ β ∈ cl B w j (child j w₀ s), f β = ∑ β ∈ cl B w (j - 1) w₀, f β := by
  classical
  have hpj : p ^ j = p ^ (j - 1) * p := by rw [← pow_succ]; congr 1; lia
  rw [← Finset.sum_fiberwise_of_maps_to (s := cl B w (j - 1) w₀) (t := Finset.range p)
    (g := fun β => (w β).val / p ^ (j - 1) % p)
    fun β _ => Finset.mem_range.2 (Nat.mod_lt _ hp.out.pos)]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr ?_ fun _ _ => rfl
  have hs' := Finset.mem_range.1 hs
  have hpp : 0 < p ^ (j - 1) := pow_pos hp.out.pos _
  ext β
  simp only [cl, Finset.mem_filter, val_child hj1 hjn w₀ hs', Nat.mod_eq_of_lt (child_lt hj1 w₀ hs')]
  rw [hpj, Nat.mod_mul]
  have h1 := Nat.mod_lt (w β).val hpp
  have h2 := Nat.mod_lt w₀.val hpp
  constructor
  · rintro ⟨h, h3⟩
    have h4 := congrArg (· % p ^ (j - 1)) h3
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h4
    rw [h4] at h3
    exact ⟨⟨h, h4⟩, Nat.eq_of_mul_eq_mul_left hpp (Nat.add_left_cancel h3)⟩
  · rintro ⟨⟨h, h3⟩, h4⟩
    exact ⟨h, by rw [h3, h4]⟩

theorem sum_card_child (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (w₀ : ZMod (p ^ (n + 1))) :
    ∑ s ∈ Finset.range p, (cl B w j (child j w₀ s)).card = (cl B w (j - 1) w₀).card := by
  simpa only [Finset.card_eq_sum_ones] using sum_child (B := B) (w := w) hj1 hjn (fun _ => 1) w₀

/-- Every class modulo `p ^ j` is a child of its class modulo `p ^ (j - 1)`. -/
theorem exists_cl_eq_child (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (w₀ : ZMod (p ^ (n + 1))) :
    ∃ s < p, (child j w₀ s).val % p ^ j = w₀.val % p ^ j := by
  refine ⟨w₀.val / p ^ (j - 1) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
  have hs := Nat.mod_lt (w₀.val / p ^ (j - 1)) hp.out.pos
  rw [val_child hj1 hjn w₀ hs, Nat.mod_eq_of_lt (child_lt hj1 w₀ hs), ← Nat.mod_mul, ← pow_succ]
  congr 2
  lia

end Child

/-! ### Blocks -/

section Block

variable [NeZero b] {A : Finset ι} {B : Finset κ} {x : ι → ZMod b} {y : κ → ZMod b}
  {z : ι → ZMod (p ^ (n + 1))} {w : κ → ZMod (p ^ (n + 1))} {j : ℕ}

variable (B x y z w) in
/-- The sums of `C(a, a', β)` over the columns `w ≡ w₀` modulo `p ^ j`, for the rows of `S` that agree
modulo `p ^ (n + 2 - j)`. -/
noncomputable def block (j : ℕ) (S : Finset ι) (w₀ : ZMod (p ^ (n + 1))) : Matrix S S ℂ :=
  Matrix.of fun i i' => if (z i).val % p ^ (n + 1 - j + 1) = (z i').val % p ^ (n + 1 - j + 1) then
    Qj B x y w j w₀ i i' else 0

variable (B x y z w) in
/-- A square root of a block: one column for each column of the class and each class of rows. -/
noncomputable def blockRoot (j : ℕ) (S : Finset ι) (w₀ : ZMod (p ^ (n + 1))) :
    Matrix S ({β // β ∈ cl B w j w₀} × Fin (p ^ (n + 1))) ℂ :=
  Matrix.of fun i l =>
    if (z i).val % p ^ (n + 1 - j + 1) = l.2 then stdAddChar (x i * y l.1) else 0

theorem block_eq_mul (j : ℕ) (S : Finset ι) (w₀ : ZMod (p ^ (n + 1))) :
    block B x y z w j S w₀ = blockRoot B x y z w j S w₀ * (blockRoot B x y z w j S w₀)ᴴ := by
  have hlt : ∀ i, (z i).val % p ^ (n + 1 - j + 1) < p ^ (n + 1) := fun i =>
    (Nat.mod_le _ _).trans_lt (z i).val_lt
  ext i i'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ β : {β // β ∈ cl B w j w₀}, ∑ g : Fin (p ^ (n + 1)),
      blockRoot B x y z w j S w₀ i (β, g) * (blockRoot B x y z w j S w₀)ᴴ (β, g) i' =
        if (z i).val % p ^ (n + 1 - j + 1) = (z i').val % p ^ (n + 1 - j + 1) then
          cc x y i i' β else 0 := fun β => by
    rw [Finset.sum_eq_single ⟨_, hlt i⟩]
    · simp only [blockRoot, Matrix.of_apply, conjTranspose_apply, ite_true, RCLike.star_def]
      by_cases h : (z i).val % p ^ (n + 1 - j + 1) = (z i').val % p ^ (n + 1 - j + 1)
      · rw [ite_eq_left h.symm, ite_eq_left h, cc, ← AddChar.map_neg_eq_conj,
          ← AddChar.map_add_eq_mul, sub_mul, sub_eq_add_neg]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, map_zero, mul_zero]
    · intro g _ hg
      simp only [blockRoot, Matrix.of_apply]
      rw [ite_eq_right fun h => hg (Fin.ext h.symm), zero_mul]
    · simp
  rw [Finset.sum_congr rfl fun β _ => h1 β]
  simp only [block, Matrix.of_apply]
  split_ifs
  · rw [Qj, ← Finset.sum_coe_sort]
    rfl
  · simp

theorem posSemidef_block (j : ℕ) (S : Finset ι) (w₀ : ZMod (p ^ (n + 1))) :
    (block B x y z w j S w₀).PosSemidef := by
  rw [block_eq_mul]
  exact posSemidef_self_mul_conjTranspose _

omit hp [NeZero b] in
theorem mem_cl_down {t : ZMod (p ^ (n + 1))} {h h' : ℕ} (hh : h ≤ h') {a a' : ι}
    (h0 : (z a).val % p ^ h' = (z a').val % p ^ h') (ha : a ∈ A) (ha' : a' ∈ cl A z h t) :
    a ∈ cl A z h t := by
  have h1 := congrArg (· % p ^ h) h0
  simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hh)] at h1
  exact mem_cl.2 ⟨ha, h1.trans (mem_cl.1 ha').2⟩

/-- For two rows that agree modulo `p ^ (n + 1 - j)` and no more, the sums over the children of a
class are equal. -/
theorem mul_Qj_eq_of_mod (hrow : RowOrth A B x y (n + 1) z w) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    {a a' : ι} (ha : a ∈ A) (ha' : a' ∈ A)
    (h0 : (z a).val % p ^ (n + 1 - j) = (z a').val % p ^ (n + 1 - j))
    (h1 : (z a).val % p ^ (n + 1 - j + 1) ≠ (z a').val % p ^ (n + 1 - j + 1))
    (w₀ : ZMod (p ^ (n + 1))) :
    (p : ℂ) * Qj B x y w j w₀ a a' = Qj B x y w (j - 1) w₀ a a' := by
  have hne : a ≠ a' := fun h => h1 (by rw [h])
  obtain ⟨d, hd, hdp⟩ : ∃ d, (z a - z a').val = p ^ (n + 1 - j) * d ∧ ¬ p ∣ d := by
    obtain ⟨d, hd⟩ := (mod_eq_iff (Nat.sub_le _ _) _ _).1 h0
    refine ⟨d, hd, fun ⟨e, he⟩ => h1 ((mod_eq_iff (by lia) _ _).2 ⟨e, ?_⟩)⟩
    rw [hd, he, pow_succ, mul_assoc]
  exact mul_Qj_eq hrow ha ha' hne hj1 hjn hd hdp w₀

omit hp in
theorem Qj_congr {w₀ w₁ : ZMod (p ^ (n + 1))} (h : w₀.val % p ^ j = w₁.val % p ^ j) (a a' : ι) :
    Qj B x y w j w₀ a a' = Qj B x y w j w₁ a a' := by
  rw [Qj, Qj, h]

/-- **The common defect.** `|A| D - D²` depends only on the class modulo `p ^ (j - 1)`. -/
theorem card_smul_block_sub (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (t : ZMod (p ^ (n + 1))) {w₀ w₁ : ZMod (p ^ (n + 1))}
    (hw : w₁.val % p ^ (j - 1) = w₀.val % p ^ (j - 1)) :
    (A.card : ℂ) • block B x y z w j (cl A z (n + 1 - j) t) w₁ -
      block B x y z w j (cl A z (n + 1 - j) t) w₁ * block B x y z w j (cl A z (n + 1 - j) t) w₁ =
    (A.card : ℂ) • block B x y z w j (cl A z (n + 1 - j) t) w₀ -
      block B x y z w j (cl A z (n + 1 - j) t) w₀ * block B x y z w j (cl A z (n + 1 - j) t) w₀ := by
  classical
  set S := cl A z (n + 1 - j) t
  have hSA : ∀ i : S, (i : ι) ∈ A := fun i => (mem_cl.1 i.2).1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let E : S → S → ℂ := fun i i' =>
    if (z i).val % p ^ (n + 1 - j + 1) = (z i').val % p ^ (n + 1 - j + 1) then 0 else
      (p : ℂ)⁻¹ * Qj B x y w (j - 1) w₀ i i'
  suffices h : ∀ w₁ : ZMod (p ^ (n + 1)), w₁.val % p ^ (j - 1) = w₀.val % p ^ (j - 1) →
      (A.card : ℂ) • block B x y z w j S w₁ - block B x y z w j S w₁ * block B x y z w j S w₁ =
        Matrix.of fun i i' : S =>
          if (z i).val % p ^ (n + 1 - j + 1) = (z i').val % p ^ (n + 1 - j + 1) then
            ∑ l, E i l * E l i' else 0 from (h w₁ hw).trans (h w₀ rfl).symm
  intro w₁ hw
  set D := block B x y z w j S w₁
  have hQ : ∀ i i' : S, Qj B x y w j w₁ i i' = D i i' + E i i' := by
    intro i i'
    simp only [D, E, block, Matrix.of_apply]
    split_ifs with hii
    · simp
    · rw [zero_add, eq_inv_mul_iff_mul_eq₀ hp0, mul_Qj_eq_of_mod hrow hj1 hjn (hSA i) (hSA i')
        ((mem_cl.1 i.2).2.trans (mem_cl.1 i'.2).2.symm) hii, Qj_congr hw]
  ext i i'
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs with hii
  · have hsq := sum_Qj_mul_Qj (x := x) (y := y) hrow hAB (Nat.sub_le (n + 1) j) w₁ t i.2 i'.2
    rw [Nat.sub_sub_self hjn, ← Finset.sum_coe_sort S, Finset.sum_congr rfl fun l _ => show _ =
      D i l * D l i' + E i l * E l i' by
        rw [hQ, hQ]
        by_cases hl : (z i).val % p ^ (n + 1 - j + 1) = (z l).val % p ^ (n + 1 - j + 1)
        · simp [D, block, E, hl, ← hii]
        · simp [D, block, E, hl, ← hii, Ne.symm hl], Finset.sum_add_distrib, hQ i i',
      show E i i' = 0 from ite_eq_left hii] at hsq
    linear_combination -hsq
  · rw [show D i i' = 0 from ite_eq_right hii, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : (z i).val % p ^ (n + 1 - j + 1) = (z l).val % p ^ (n + 1 - j + 1)
    · simp [D, block, ← h1, hii]
    · simp [D, block, h1]

open Classical in
/-- **The sum of the blocks** of the children is at most `|A|`: it squares to `|A|` times itself. -/
theorem posSemidef_sub_sum_block (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (hA : A.card ≠ 0) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (t w₀ : ZMod (p ^ (n + 1))) :
    ((A.card : ℂ) • (1 : Matrix (cl A z (n + 1 - j) t) (cl A z (n + 1 - j) t) ℂ) -
      ∑ s ∈ Finset.range p, block B x y z w j (cl A z (n + 1 - j) t) (child j w₀ s)).PosSemidef := by
  set S := cl A z (n + 1 - j) t
  set G := ∑ s ∈ Finset.range p, block B x y z w j S (child j w₀ s)
  have hG : ∀ i i', G i i' =
      if (z i).val % p ^ (n + 1 - j + 1) = (z i').val % p ^ (n + 1 - j + 1) then
        Qj B x y w (j - 1) w₀ i i' else 0 := fun i i' => by
    simp only [G, Matrix.sum_apply]
    split_ifs with hii
    · refine Eq.trans ?_ (sum_child (B := B) (w := w) hj1 hjn (cc x y i i') w₀)
      exact Finset.sum_congr rfl fun s _ => ite_eq_left hii
    · exact Finset.sum_eq_zero fun s _ => ite_eq_right hii
  have hGH : Gᴴ = G := (posSemidef_sum _ fun s _ => posSemidef_block j S _).isHermitian
  have hGG : G * G = (A.card : ℂ) • G := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [hG]
    split_ifs with hii
    · have hmem : ∀ {i₁ : S}, (z i).val % p ^ (n + 1 - j + 1) = (z i₁).val % p ^ (n + 1 - j + 1) →
          (i₁ : ι) ∈ cl A z (n + 1 - j + 1) (z i) :=
        fun {i₁} h => mem_cl.2 ⟨(mem_cl.1 i₁.2).1, h.symm⟩
      have hsq := sum_Qj_mul_Qj (x := x) (y := y) hrow hAB (h := n + 1 - j + 1) (by lia) w₀ (z i)
        (hmem rfl) (hmem hii)
      rw [show n + 1 - (n + 1 - j + 1) = j - 1 by lia] at hsq
      rw [← hsq]
      have hsub : cl A z (n + 1 - j + 1) (z i) = S.filter fun l =>
          (z l).val % p ^ (n + 1 - j + 1) = (z i).val % p ^ (n + 1 - j + 1) := by
        ext l
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨mem_cl_down (Nat.le_succ _) (mem_cl.1 h).2 (mem_cl.1 h).1 i.2,
          (mem_cl.1 h).2⟩, fun ⟨h1, h2⟩ => mem_cl.2 ⟨(mem_cl.1 h1).1, h2⟩⟩
      rw [hsub, Finset.sum_filter, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : (z i).val % p ^ (n + 1 - j + 1) = (z l).val % p ^ (n + 1 - j + 1)
      · rw [ite_eq_left hl, ite_eq_left (hl.symm.trans hii), ite_eq_left hl.symm]
      · rw [ite_eq_right hl, zero_mul, ite_eq_right (Ne.symm hl)]
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : (z i).val % p ^ (n + 1 - j + 1) = (z l).val % p ^ (n + 1 - j + 1)
      · rw [ite_eq_right fun h => hii (hl.trans h), mul_zero]
      · rw [ite_eq_right hl, zero_mul]
  have hk : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hA
  have h1 : (A.card : ℂ) • (1 : Matrix S S ℂ) - G = (A.card : ℂ)⁻¹ •
      (((A.card : ℂ) • (1 : Matrix S S ℂ) - G)ᴴ * ((A.card : ℂ) • (1 : Matrix S S ℂ) - G)) := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hGH, star_natCast,
      eq_inv_smul_iff₀ hk]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hGG, smul_sub]
    abel
  rw [h1]
  exact (posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.2 (Nat.cast_nonneg _))

/-! ### The child cut -/

omit hp in
theorem Qj_self (w₀ : ZMod (p ^ (n + 1))) (a : ι) :
    Qj B x y w j w₀ a a = (cl B w j w₀).card := by
  simp [Qj, cc, cl]

/-- **The child cut.** Let `p` be odd and `|A| = c p`. For a class of rows modulo `p ^ (n + 2 - j)` and
a class of columns modulo `p ^ j`, `c` divides the product of the two sizes. -/
theorem dvd_card_mul_card_child (hrow : RowOrth A B x y (n + 1) z w) (hAB : A.card = B.card)
    (hp2 : p ≠ 2) {c : ℕ} (hA : A.card = c * p) (hc : c ≠ 0) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (t w₀ : ZMod (p ^ (n + 1))) :
    c ∣ (cl A z (n + 1 - j + 1) t).card * (cl B w j w₀).card := by
  classical
  have hA0 : A.card ≠ 0 := hA ▸ Nat.mul_ne_zero hc hp.out.ne_zero
  have hT : 3 ≤ (Finset.range p).card := by
    have := hp.out.two_le
    simp only [Finset.card_range]
    lia
  set S := cl A z (n + 1 - j) t
  set U := cl A z (n + 1 - j + 1) t
  have hUS : ∀ i : U, (i : ι) ∈ S := fun i => by
    have h1 := congrArg (· % p ^ (n + 1 - j)) (mem_cl.1 i.2).2
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ (n + 1 - j)))] at h1
    exact mem_cl.2 ⟨(mem_cl.1 i.2).1, h1⟩
  -- the block of the rows of `U`
  let f : U → S := fun i => ⟨i, hUS i⟩
  let D : ℕ → Matrix U U ℂ := fun s => (block B x y z w j S (child j w₀ s)).submatrix f f
  have hsq : ∀ s, D s * D s = (block B x y z w j S (child j w₀ s) *
      block B x y z w j S (child j w₀ s)).submatrix f f := fun s => by
    ext i i'
    rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    have hf : Function.Injective f := fun i i' h => Subtype.ext (congrArg (fun u : S => (u : ι)) h)
    refine (Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun l => block B x y z w j S (child j w₀ s) (f i) l *
        block B x y z w j S (child j w₀ s) l (f i')) hf.injOn).symm.trans ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    rw [show block B x y z w j S (child j w₀ s) (f i) l = 0 from ite_eq_right fun h => hl ?_,
      zero_mul]
    exact Finset.mem_image.2 ⟨⟨l, mem_cl.2 ⟨(mem_cl.1 l.2).1, h.symm.trans (mem_cl.1 i.2).2⟩⟩,
      Finset.mem_univ _, rfl⟩
  have hmod : ∀ s ∈ Finset.range p, (child j w₀ s).val % p ^ (j - 1) = w₀.val % p ^ (j - 1) :=
    fun s hs => child_mod hj1 hjn w₀ (Finset.mem_range.1 hs)
  have htr : ∀ s, (D s).trace = (U.card * (cl B w j (child j w₀ s)).card : ℕ) := fun s => by
    simp [D, f, Matrix.trace, block, Qj_self]
  have hcong : ∀ s ∈ Finset.range p, ∀ s' ∈ Finset.range p,
      ((A.card : ℤ) ∣ (U.card * (cl B w j (child j w₀ s)).card : ℕ) -
        (U.card * (cl B w j (child j w₀ s')).card : ℕ)) := fun s hs s' hs' => by
    obtain ⟨m, hm⟩ := exists_trace_sub_eq hT (D := D) (Nat.cast_ne_zero.2 hA0)
      (fun s _ => (posSemidef_block j S _).submatrix f) (fun s hs s' hs' => by
        rw [hsq, hsq]
        exact congrArg (Matrix.submatrix · f f) (card_smul_block_sub hrow hAB hj1 hjn t
          ((hmod s hs).trans (hmod s' hs').symm)))
      (by
        have h1 := (posSemidef_sub_sum_block hrow hAB hA0 hj1 hjn t w₀).submatrix f
        convert h1 using 1
        ext i i'
        simp [D, f, Matrix.sum_apply, Matrix.one_apply, S]) hs hs'
    refine ⟨m, ?_⟩
    rw [htr, htr] at hm
    exact_mod_cast hm
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_cl_eq_child hj1 hjn w₀
  have h0 : cl B w j w₀ = cl B w j (child j w₀ s₀) := by simp only [cl, hs₀']
  -- the sum over the children
  have hsum := card_dvd_card_mul_card hrow hAB hA0 (h := n + 1 - j + 1) (by lia) t w₀
  rw [show n + 1 - (n + 1 - j + 1) = j - 1 by lia, ← sum_card_child hj1 hjn, Finset.mul_sum] at hsum
  have h1 : (A.card : ℤ) ∣ ∑ s ∈ Finset.range p, (((U.card * (cl B w j (child j w₀ s)).card : ℕ) : ℤ) -
      (U.card * (cl B w j (child j w₀ s₀)).card : ℕ)) :=
    Finset.dvd_sum fun s hs => hcong s hs s₀ (Finset.mem_range.2 hs₀)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 := (dvd_sub_right (by exact_mod_cast hsum)).1 h1
  have h3 : c * p ∣ U.card * (cl B w j (child j w₀ s₀)).card * p := by
    rw [← hA, mul_comm _ p]
    exact_mod_cast h2
  rw [h0]
  exact Nat.dvd_of_mul_dvd_mul_right hp.out.pos h3

end Block

end Digits

end TilingCanons
