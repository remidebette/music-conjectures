module

public import KnownResults.Combinatorics.Additive.SidonCubes
public import KnownResultsPaperLib.Combinatorics.Additive.ParabolaSidon
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Sidon sets of square-root size in `F × F` and in elementary abelian groups

For every finite field `F`, the group `F × F` has a Sidon set in the sense of Babai and Sós with
`|F| = √|F × F|` elements: the parabola `(x, x ^ 2)` in odd characteristic, the curve `(x, x ^ 3)`
in characteristic two. A group in which `p x = 0` for every `x`, with `p` prime, is a power of
`ZMod p`. It contains `F × F`, for a field `F` of characteristic `p`, with index `1` or `p`, so it has a
Sidon set `S` with `|G| ≤ p |S| ^ 2`.

* `Finset.exists_isBabaiSosSidon_prod_self`: `F × F`, with `|F|` elements;
* `Finset.exists_isBabaiSosSidon_prod_self_sqrt_le`: the same as `√|F × F| ≤ |S|`;
* `Finset.exists_isBabaiSosSidon_of_prime_nsmul`: elementary abelian `p`-groups;
* `Finset.exists_isBabaiSosSidon_sqrt_le_of_prime_nsmul`: at least `0.01 √|G|` elements when
  `p ≤ 10000`.

## Sources

* L. Babai, V. T. Sós, *Sidon sets in groups and induced subgraphs of Cayley graphs*, European J.
  Combin. 6 (1985), 101–114, [doi:10.1016/S0195-6698(85)80001-9](https://doi.org/10.1016/S0195-6698(85)80001-9),
  Proposition 5.1 p. 106.
* B. Green, *100 open problems*, problem 31, for the question with `0.01 √n` in every finite abelian
  group.

## Lean: what exists

* The parabola and its strict Sidon property are PaperLib's (AI-written and agent-reviewed), read in
  `KnownResultsPaperLib/Combinatorics/Additive/ParabolaSidon.lean`.
-/

@[expose] public section

namespace Finset

/-- **Babai and Sós, every finite field.** For a finite field `F`, the group `F × F` has a Sidon set
in the sense of Babai and Sós with `|F|` elements. -/
theorem exists_isBabaiSosSidon_prod_self (F : Type*) [Field F] [Finite F] :
    ∃ S : Finset (F × F), S.IsBabaiSosSidon ∧ #S = Nat.card F := by
  classical
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  by_cases hF : ringChar F = 2
  · have : CharP F 2 := ringChar.of_eq hF
    exact ⟨_, isBabaiSosSidon_cubicSidonFinset F, card_cubicSidonFinset F⟩
  · exact ⟨_, isBabaiSosSidon_parabolaSidonFinset F hF⟩

/-- For a finite field `F`, the group `F × F` has a Sidon set in the sense of Babai and Sós with at
least `√|F × F|` elements. -/
theorem exists_isBabaiSosSidon_prod_self_sqrt_le (F : Type*) [Field F] [Finite F] :
    ∃ S : Finset (F × F), S.IsBabaiSosSidon ∧ √(Nat.card (F × F) : ℝ) ≤ #S := by
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_prod_self F
  refine ⟨S, hS, ?_⟩
  rw [h, Nat.card_prod, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]

/-- A finite vector space `G` over `ZMod p` has a Sidon set `S` in the sense of Babai and Sós with
`|G| ≤ p |S| ^ 2`: it contains `F × F`, for a field `F` of characteristic `p`, with index `1` or
`p`. -/
theorem exists_isBabaiSosSidon_of_module_zmod (p : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G]
    [Finite G] [Module (ZMod p) G] :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ Nat.card G ≤ p * #S ^ 2 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcard : Nat.card G = p ^ Module.finrank (ZMod p) G := by
    simpa using Module.natCard_eq_pow_finrank (K := ZMod p) (V := G)
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank (ZMod p) G = d := ⟨_, rfl⟩
  rw [hd] at hcard
  rcases Nat.eq_zero_or_pos (d / 2) with hj | hj
  · refine ⟨{0}, by simp [IsBabaiSosSidon], ?_⟩
    rw [hcard, card_singleton, one_pow, mul_one]
    exact (Nat.pow_le_pow_right hp (by omega : d ≤ 1)).trans (pow_one p).le
  let F := GaloisField p (d / 2)
  obtain ⟨S, hS, hcS⟩ := exists_isBabaiSosSidon_prod_self F
  have hF : Module.finrank (ZMod p) (F × F) ≤ d := by
    rw [Module.finrank_prod, GaloisField.finrank p hj.ne']
    omega
  obtain ⟨f, hf⟩ : ∃ f : (F × F) →ₗ[ZMod p] G, Function.Injective f :=
    ⟨_, (Module.finBasis (ZMod p) (F × F)).injective_constr_of_linearIndependent (R₂ := ℕ)
      ((Module.finBasisOfFinrankEq (ZMod p) G hd).linearIndependent.comp _
        (Fin.castLE_injective hF))⟩
  refine ⟨S.image f, hS.image_of_injective f hf, ?_⟩
  rw [card_image_of_injective _ hf, hcS, GaloisField.card p _ hj.ne', hcard, ← pow_mul,
    ← pow_succ']
  exact Nat.pow_le_pow_right hp (by omega)

/-- **Elementary abelian groups.** If `p x = 0` for every `x` of the finite abelian group `G`, with
`p` prime, then `G` has a Sidon set `S` in the sense of Babai and Sós with `|G| ≤ p |S| ^ 2`. -/
theorem exists_isBabaiSosSidon_of_prime_nsmul {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : ∀ x : G, p • x = 0) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ Nat.card G ≤ p * #S ^ 2 :=
  have : Fact p.Prime := ⟨hp⟩
  letI : Module (ZMod p) G := AddCommGroup.zmodModule hG
  exists_isBabaiSosSidon_of_module_zmod p G

/-- If `p x = 0` for every `x` of the finite abelian group `G`, with `p ≤ 10000` prime, then `G` has
a Sidon set in the sense of Babai and Sós with at least `0.01 √|G|` elements. -/
theorem exists_isBabaiSosSidon_sqrt_le_of_prime_nsmul {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hp' : p ≤ 10000) (hG : ∀ x : G, p • x = 0) :
    ∃ S : Finset G, S.IsBabaiSosSidon ∧ 0.01 * √(Nat.card G : ℝ) ≤ #S := by
  obtain ⟨S, hS, h⟩ := exists_isBabaiSosSidon_of_prime_nsmul hp hG
  refine ⟨S, hS, ?_⟩
  have h' := Nat.mul_le_mul_right (#S ^ 2) hp'
  have : √(Nat.card G : ℝ) ≤ 100 * #S := Real.sqrt_le_iff.2 ⟨by positivity, by
    exact_mod_cast (show Nat.card G ≤ (100 * #S) ^ 2 by nlinarith)⟩
  linarith

end Finset
