module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Translation-invariant families of sets on a prime number of points

Let `p` be a prime and `S`, `S'` two families of subsets of `ZMod p` that every translation
`x ↦ x + c` carries onto themselves. If some bijection of `ZMod p` carries `S` onto `S'`, then an
affine bijection `x ↦ u x + b` (`u ≠ 0`) does (`ZMod.exists_affine_of_perm_map_eq`).

In the language of the sources: `ZMod p` is a CI-group for every family of subsets (indeed for
every relational structure), the case `n = p` of Pálfy's theorem. The proof is Babai's: the
translations and their conjugate by the bijection are two subgroups of order `p` of the group of
bijections keeping `S`, which has order dividing `p!`, so both are Sylow `p`-subgroups and are
conjugate there; a bijection that conjugates the translations to themselves is affine.

**Sources.** L. Babai, "Isomorphism problem for a class of point-symmetric structures", Acta Math.
Acad. Sci. Hungar. 29 (1977), 329–336, Lemma 3.1 (the reduction to conjugate regular subgroups)
and the prime case; P. P. Pálfy, "Isomorphism problem for relational structures with a cyclic
automorphism", European J. Combin. 8 (1987), 35–43 (all `n` with `gcd(n, φ(n)) = 1`, and 4).
The statement here is for families of subsets (hypergraphs) only. PaperLib (v4.36.0, AI-written
and agent-reviewed) has the same Sylow argument for Cayley digraphs
(`Group.babai_isDCIGroup_of_natCard_prime`, in
`PaperLib/Combinatorics/Digraph/CayleyIsomorphism/Basic.lean`); a digraph is a binary relation, and
a family of subsets is not one, so that result does not apply here as it stands.
-/

@[expose] public section

open Finset

namespace ZMod

variable {p : ℕ} [hp : Fact p.Prime]

/-- The image of a family of subsets under a bijection of the points. -/
private def permImg (g : Equiv.Perm (ZMod p)) (S : Finset (Finset (ZMod p))) :
    Finset (Finset (ZMod p)) :=
  S.image fun s => s.map g.toEmbedding

omit hp in
private theorem permImg_mul (g h : Equiv.Perm (ZMod p)) (S : Finset (Finset (ZMod p))) :
    permImg (g * h) S = permImg g (permImg h S) := by
  simp only [permImg, image_image]
  refine image_congr fun s _ => ?_
  simp only [Function.comp_apply, map_map]
  rfl

omit hp in
private theorem permImg_one (S : Finset (Finset (ZMod p))) : permImg 1 S = S := by
  simp only [permImg]
  conv_rhs => rw [← image_id (s := S)]
  refine image_congr fun s _ => ?_
  ext x; simp [Equiv.Perm.one_def]

/-- The bijections keeping a family of subsets. -/
private def keepGroup (S : Finset (Finset (ZMod p))) : Subgroup (Equiv.Perm (ZMod p)) where
  carrier := {g | permImg g S = S}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at *
    rw [permImg_mul, hh, hg]
  one_mem' := permImg_one S
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg, ← permImg_mul, inv_mul_cancel, permImg_one]

private theorem addRight_one_zpow (j : ℤ) :
    (Equiv.addRight (1 : ZMod p)) ^ j = Equiv.addRight (j : ZMod p) := by
  induction j using Int.induction_on with
  | zero => ext x; simp
  | succ i ih =>
    rw [zpow_add_one, ih]; ext x; simp; ring
  | pred i ih =>
    rw [zpow_sub_one, ih]; ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight, Equiv.Perm.inv_def,
      Equiv.addRight_symm, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    ring

/-- `p ^ 2` does not divide `p!`. -/
private theorem not_sq_dvd_factorial : ¬ p ^ 2 ∣ p.factorial := by
  intro h
  have hp1 : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos hp.out.pos).symm
  rw [hp1, Nat.factorial_succ, ← hp1, pow_two] at h
  have := Nat.dvd_of_mul_dvd_mul_left hp.out.pos h
  have := (Nat.Prime.dvd_factorial hp.out).mp this
  omega

/-- **Two families of subsets of `ZMod p` kept by the translations, carried onto each other by a
bijection, are carried onto each other by an affine bijection.** -/
theorem exists_affine_of_perm_map_eq (S S' : Finset (Finset (ZMod p)))
    (hS : ∀ c : ZMod p, S.image (fun s => s.map (Equiv.addRight c).toEmbedding) = S)
    (hS' : ∀ c : ZMod p, S'.image (fun s => s.map (Equiv.addRight c).toEmbedding) = S')
    (e : Equiv.Perm (ZMod p)) (he : S.image (fun s => s.map e.toEmbedding) = S') :
    ∃ u b : ZMod p, u ≠ 0 ∧ S.image (fun s => s.image fun x => u * x + b) = S' := by
  set G := keepGroup S
  set τ := Equiv.addRight (1 : ZMod p)
  have he' : permImg e S = S' := he
  have heinv : permImg e⁻¹ S' = S := by
    rw [← he', ← permImg_mul, inv_mul_cancel, permImg_one]
  have hτ : τ ∈ G := hS 1
  have hσ : e⁻¹ * τ * e ∈ G := by
    change permImg _ S = S
    rw [permImg_mul, permImg_mul, he', show permImg τ S' = S' from hS' 1, heinv]
  -- the two subgroups of order `p`
  have hτp : orderOf τ = p := by
    refine orderOf_eq_prime ?_ ?_
    · have := addRight_one_zpow (p := p) p
      rw [zpow_natCast] at this
      rw [this]; ext x; simp
    · intro h
      have := congrArg (fun f : Equiv.Perm (ZMod p) => f 0) h
      simp [τ] at this
  have hσp : orderOf (e⁻¹ * τ * e) = p := by
    have : e⁻¹ * τ * e = MulAut.conj e⁻¹ τ := by simp
    rw [this, MulEquiv.orderOf_eq, hτp]
  set P := Subgroup.zpowers (⟨τ, hτ⟩ : G)
  set Q := Subgroup.zpowers (⟨e⁻¹ * τ * e, hσ⟩ : G)
  have hcardP : Nat.card P = p := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hτp]
  have hcardQ : Nat.card Q = p := by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hσp]
  have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card G).factorization p = 1 := by
    have h1' := Subgroup.card_subgroup_dvd_card P
    rw [hcardP] at h1'
    have h1 : p ^ 1 ∣ Nat.card G := by rwa [pow_one]
    have h2 : ¬ p ^ 2 ∣ Nat.card G := fun h => not_sq_dvd_factorial (p := p)
      (h.trans ((Subgroup.card_subgroup_dvd_card G).trans (by
        rw [Nat.card_perm, Nat.card_zmod])))
    rw [hp.out.pow_dvd_iff_le_factorization hG0] at h1 h2
    omega
  let P' : Sylow p G := Sylow.ofCard P (by rw [hcardP, hfac, pow_one])
  let Q' : Sylow p G := Sylow.ofCard Q (by rw [hcardQ, hfac, pow_one])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P' Q'
  -- the conjugating element
  have hmem : (⟨e⁻¹ * τ * e, hσ⟩ : G) ∈ ((g • P' : Sylow p G) : Subgroup G) := by
    rw [hg]; exact Subgroup.mem_zpowers _
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨m, hm, hgm⟩ := hmem
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
  have hconj : (g : Equiv.Perm (ZMod p)) * τ ^ j * (g : Equiv.Perm (ZMod p))⁻¹ = e⁻¹ * τ * e := by
    have := congrArg Subtype.val hgm
    simpa [MulAut.smul_def] using this
  set f : Equiv.Perm (ZMod p) := e * g with hf
  have hfτ : f * τ ^ j = τ * f := by
    have h2 : (g : Equiv.Perm (ZMod p)) * τ ^ j = e⁻¹ * τ * e * g :=
      mul_inv_eq_iff_eq_mul.mp hconj
    rw [hf, mul_assoc, h2]
    group
  set J : ZMod p := (j : ZMod p)
  have hstep : ∀ x, f (x + J) = f x + 1 := by
    intro x
    have := congrArg (fun φ : Equiv.Perm (ZMod p) => φ x) hfτ
    simpa [τ, addRight_one_zpow, J] using this
  have hJ : J ≠ 0 := by
    intro h0
    have := hstep 0
    rw [h0, add_zero] at this
    exact one_ne_zero (add_left_cancel (this.symm.trans (add_zero _).symm))
  have hlin : ∀ m : ℕ, f (m * J) = f 0 + m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hstep, ih, add_assoc]
  set K : ZMod p := J⁻¹ with hK
  have hKJ : K * J = 1 := inv_mul_cancel₀ hJ
  have haff : ∀ x, f x = K * x + f 0 := by
    intro x
    have hx : (((x * K).val : ℕ) : ZMod p) * J = x := by
      rw [ZMod.natCast_zmod_val, mul_assoc, hKJ, mul_one]
    conv_lhs => rw [← hx]
    rw [hlin, ZMod.natCast_zmod_val]
    ring
  refine ⟨K, f 0, left_ne_zero_of_mul_eq_one hKJ, ?_⟩
  have hfS : permImg f S = S' := by
    rw [hf, permImg_mul, show permImg (g : Equiv.Perm (ZMod p)) S = S from g.2, he']
  rw [← hfS, permImg]
  refine image_congr fun s _ => ?_
  rw [map_eq_image]
  exact image_congr fun x _ => (haff x).symm

end ZMod
