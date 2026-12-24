module

public import KnownResults.Combinatorics.Additive.SidonWittTwo
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Products of clocks of four notes have Sidon sets of square-root size

For a finite field `F` of characteristic two and dimension `m` over `ZMod 2`, the group `WittTwo F`
of Witt vectors of length two is a product of `m` clocks of four notes:
`WittTwo.addEquivPiZModFour`. The lifts `τ (b i)` of a basis of `F` are the `m` independent
clocks. Through it, the Teichmüller set gives a Sidon set of `2 ^ m` elements in
`(ℤ / 4) ^ m`, a group of order `4 ^ m`: `Finset.exists_isBabaiSosSidon_pi_zmod_four`.

The map from `(ℤ / 4) ^ m` is onto, so it is bijective by counting:

* `2 τ x = (0, x ^ 2)`, and `x ↦ x ^ 2` is onto, so every carry `(0, y)` is in the image;
* the first coordinates of the image are the sums of basis vectors, so every `x`;
* `g` minus an element of the image with the same first coordinate is a carry.

## Sources

* S. Eberhard, F. Manners, *The apparent structure of dense Sidon sets*, Electron. J. Combin.
  30(1) (2023), [arXiv:2107.05744](https://arxiv.org/abs/2107.05744), p. 8: a Sidon set of
  `2 ^ d` elements in `C₄ ^ d`.
* C. Kaspers, A. Pott, J. Combin. Des. 27 (2019), [arXiv:1807.02055](https://arxiv.org/abs/1807.02055),
  Proposition 5.8 pp. 15–16, for the Galois ring `GR(4, r)`.
-/

@[expose] public section

open Finset

namespace WittTwo

variable {F : Type*} [Field F] [CharP F 2]

/-- Doubling lands in the carries: `2 a = (0, a₀ ^ 2)`. -/
theorem two_nsmul_eq (a : WittTwo F) : 2 • a = inr (a.fst ^ 2) := by
  rw [two_nsmul]
  ext <;> simp [CharTwo.add_self_eq_zero, sq]

/-- Every element of `WittTwo F` has order dividing four. -/
theorem four_nsmul_eq_zero (a : WittTwo F) : 4 • a = 0 := by
  rw [show 4 = 2 * 2 from rfl, mul_nsmul, two_nsmul_eq, two_nsmul_eq]
  ext <;> simp

omit [CharP F 2] in
/-- An element with first coordinate `0` is a carry. -/
theorem eq_inr_of_fst_eq_zero {a : WittTwo F} (h : a.fst = 0) : a = inr a.snd := by
  ext <;> simp [h]

variable [Fintype F] [Module (ZMod 2) F] {m : ℕ}

/-- **`WittTwo F` is a product of `m` clocks of four notes**, for a finite field `F` of
characteristic two and dimension `m` over `ZMod 2`. -/
noncomputable def addEquivPiZModFour (hm : Module.finrank (ZMod 2) F = m) :
    (Fin m → ZMod 4) ≃+ WittTwo F := by
  classical
  letI : Module (ZMod 4) (WittTwo F) := AddCommGroup.zmodModule four_nsmul_eq_zero
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod 2) F hm
  let φ := Fintype.linearCombination (ZMod 4) fun i => teichmuller (b i)
  have hfst : ∀ n, (φ n).fst = ∑ i, (n i).val • b i := by
    intro n
    change fstHom (φ n) = _
    simp only [φ, Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_nsmul fstHom (n i).val (teichmuller (b i))
  have hA : ∀ x : F, ∃ n, (φ n).fst = x := by
    intro x
    refine ⟨fun i => ((b.repr x i).val : ZMod 4), ?_⟩
    rw [hfst]
    conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (b.repr x i).val < 4 := (ZMod.val_lt _).trans (by norm_num)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2, ← Nat.cast_smul_eq_nsmul (ZMod 2),
      ZMod.natCast_zmod_val]
  have hB : ∀ y : F, ∃ n, φ n = inr y := by
    intro y
    obtain ⟨s, rfl⟩ := (Finite.injective_iff_surjective.1 (frobenius_inj F 2)) y
    obtain ⟨n, hn⟩ := hA s
    refine ⟨2 • n, ?_⟩
    rw [map_nsmul, two_nsmul_eq, hn]
    rfl
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨n₁, hn₁⟩ := hA g.fst
    have hd : (g - φ n₁).fst = 0 := by
      change fstHom (g - φ n₁) = 0
      rw [map_sub, fstHom_apply, fstHom_apply, hn₁, sub_self]
    obtain ⟨n₂, hn₂⟩ := hB (g - φ n₁).snd
    refine ⟨n₁ + n₂, ?_⟩
    rw [map_add, hn₂, ← eq_inr_of_fst_eq_zero hd, add_sub_cancel]
  have hcard : Fintype.card (Fin m → ZMod 4) = Fintype.card (WittTwo F) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, card,
      Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hm, ← pow_mul, mul_comm, pow_mul]
    norm_num
  exact AddEquiv.ofBijective φ.toAddMonoidHom
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcard⟩)

end WittTwo

namespace Finset

/-- **Products of clocks of four notes.** The group `(ℤ / 4) ^ m`, of order `4 ^ m`, has a Sidon set
in the sense of Babai and Sós with `2 ^ m` elements. -/
theorem exists_isBabaiSosSidon_pi_zmod_four (m : ℕ) :
    ∃ S : Finset (Fin m → ZMod 4), S.IsBabaiSosSidon ∧ #S = 2 ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨{0}, by simp [IsBabaiSosSidon], by simp⟩
  let F := GaloisField 2 m
  have := Fintype.ofFinite F
  let e := WittTwo.addEquivPiZModFour (GaloisField.finrank 2 hm.ne')
  have he : Function.Injective e.symm := e.symm.injective
  refine ⟨(WittTwo.teichmullerFinset F).image e.symm,
    (WittTwo.isBabaiSosSidon_teichmullerFinset F).image_of_injective e.symm he, ?_⟩
  rw [card_image_of_injective _ he, WittTwo.card_teichmullerFinset, ← Nat.card_eq_fintype_card,
    GaloisField.card 2 m hm.ne']

end Finset
